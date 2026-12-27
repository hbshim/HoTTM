(** Translate higher inductive signatures into free equality groupoid presentations
    for [Higher Inductive] and [Higher Inductive?]. Rocq-Elpi generates
    the declarations and their computation rules. Trocq transfer registrations
    enter the foundation earlier, in [TrocqBridge]. *)
From HoTTM.Foundation Require Export FreeEqualityGroupoid.

Elpi Command hottm.hit.
Elpi Accumulate lp:{{
kind h-expr type.
type h-ref string -> list h-expr -> h-expr.
type h-pi string -> h-expr -> h-expr -> h-expr.
type h-eq h-expr -> h-expr -> h-expr.
kind h-binder type.
type h-bind string -> h-expr -> h-binder.
kind h-constructor type.
type h-point string -> h-expr -> h-constructor.
type h-path string -> h-expr -> h-expr -> h-constructor.

% The normalized signature. External telescopes can depend on earlier
% external variables. A line ends at two fully applied point operations.
kind h-result type.
type h-carrier h-result.
type h-line h-expr -> h-expr -> h-result.
kind h-rule type.
type h-op string -> list h-binder -> h-result -> h-rule.

func cat list string -> string.
cat Ss S :- std.string.concat "" Ss S.
func words list string -> string.
words Ss S :- std.string.concat " " Ss S.
func par string -> string.
par S T :- T is "(" ^ S ^ ")".
func call string, list string -> string.
call H [] H :- !.
call H Args S :- par {words [H|Args]} S.

func render h-expr -> string.
render (h-ref N As) S :- call N {std.map As render} S.
render (h-pi "" A B) S :- !, par {cat [{render A}," -> ",{render B}]} S.
render (h-pi N A B) S :- par {cat ["forall ",N," : ",{render A},", ",{render B}]} S.
render (h-eq A B) S :- call "@HoTTM.Foundation.Equality.eq" ["_",{render A},{render B}] S.

func binder-name h-binder -> string.
binder-name (h-bind N _) N.
func rule-name h-rule -> string.
rule-name (h-op N _ _) N.
func ctor-name h-constructor -> string.
ctor-name (h-point N _) N.
ctor-name (h-path N _ _) N.
func named-binder string, string, h-binder -> string.
named-binder L R (h-bind N A) S :- cat [L,N," : ",{render A},R] S.
func binders list h-binder -> string.
binders Bs S :- words {std.map Bs (named-binder "(" ")")} S.
func args list h-binder -> list string.
args Bs Ns :- std.map Bs binder-name Ns.
func quantify list h-binder, string -> string.
quantify [] T T :- !.
quantify Bs T S :- cat ["forall ",{binders Bs},", ",T] S.
func abstract list h-binder, string -> string.
abstract [] T T :- !.
abstract Bs T S :- par {cat ["fun ",{binders Bs}," => ",T]} S.

func valid-user-name string.
valid-user-name N :- if (rex.match "^hit__" N)
  (coq.error "The hit__ prefix is reserved for generated binders and quiver labels:" N) true.
func distinct list string.
distinct [].
distinct [N|Ns] :- if (std.mem Ns N) (coq.error "Duplicate HIT name or shadowed binder:" N) true,
  distinct Ns.

% These names are nominal while the carrier is still undeclared. This
% traversal rejects recursive occurrences even inside function domains.
func external-term list string, h-expr.
external-term Block (h-ref N As) :- valid-user-name N,
  if (std.mem Block N) (coq.error "Expected external data, found a HIT declaration:" N) true,
  std.forall As (external-term Block).
external-term Block (h-pi N A B) :- valid-user-name N,
  if (std.mem Block N) (coq.error "A binder shadows a HIT declaration:" N) true,
  external-term Block A, external-term Block B.
external-term Block (h-eq L R) :- external-term Block L, external-term Block R.

func telescope list string, int, h-expr -> list h-binder, h-expr.
telescope Block I (h-pi N A B) [h-bind X A|Bs] R :- !,
  external-term Block A, valid-user-name N,
  if (N = "") (X is "hit__arg" ^ int_to_string I) (X = N),
  J is I + 1, telescope Block J B Bs R.
telescope _ _ R [] R.

func same-carrier h-expr, h-expr, string.
same-carrier Expected Actual Where :-
  if (Expected = Actual) true
     (coq.error Where "must name the carrier applied to its declared parameters; got" {render Actual}).
func normalize h-expr, list string, list string, h-constructor -> h-rule.
normalize H Block Names C (h-op N Bs R) :-
  if (C = h-point N T)
    (telescope Block 0 T Bs End, same-carrier H End N, R = h-carrier)
    (C = h-path N T Ambient, same-carrier H Ambient "Ambient annotation",
     telescope Block 0 T Bs End,
     if (End = h-eq L Rt) (R = h-line L Rt)
        (coq.error "Only one-dimensional path constructors are supported:" N)),
  distinct {std.append Names {args Bs} }.

func endpoint list string, list h-rule, h-expr.
endpoint Block Points (h-ref P As) :-
  std.mem Points (h-op P Bs h-carrier), !,
  if (std.length As {std.length Bs}) true (coq.error "Wrong point constructor arity:" P),
  std.forall As (external-term Block).
endpoint _ _ E :- coq.error "A path endpoint must be an earlier point constructor applied to external data:" {render E}.

func signature string, list h-binder, list h-constructor -> list h-rule, list h-rule.
signature H Params Ctors Points Paths :-
  Block = [H|{std.map Ctors ctor-name}], std.append Block {args Params} Names,
  std.forall Names valid-user-name, distinct Names,
  std.forall Params (b\ sigma T\ b = h-bind _ T, external-term Block T),
  std.map Params (b\ r\ sigma N\ binder-name b N, r = h-ref N []) Vars,
  std.map Ctors (normalize (h-ref H Vars) Block Names) Rules,
  std.partition Rules (r\ r = h-op _ _ h-carrier) Points Paths,
  std.forall Paths (r\ sigma L R\ r = h-op _ _ (h-line L R),
    endpoint Block Points L, endpoint Block Points R).

% The following clauses project an algebra, a displayed algebra, or a
% section at a generator. External arguments are carried through unchanged.
kind h-mode type.
type dep h-mode. type prop-valued h-mode. type constant h-mode.
func parameters -> list h-binder.
func carrier-name -> string.
func scheme-prefix -> string.
func applied string, list string -> string.
applied N As S :- parameters Ps, std.append {args Ps} As Full,
  if (Full = []) (S = N) (call {cat ["@",N]} Full S).
func carrier -> string.
carrier H :- carrier-name N, applied N [] H.
func method string -> string.
method N M :- M is "hit__on_" ^ N.
func at-point string, h-expr -> string.
at-point Prefix (h-ref N As) S :-
  cat [Prefix,N] H, if (Prefix = "hit__on_") (call H {std.map As render} S)
                                      (applied H {std.map As render} S).
func path-at h-rule -> string.
path-at (h-op N Bs _) S :- applied N {args Bs} S.
func eqty string, string -> string.
eqty L R S :- call "@HoTTM.Foundation.Equality.eq" ["_",L,R] S.
func over string, string, string -> string.
over Path L R S :- call "HoTTM.Foundation.DependentEquality.Sig.lift" ["hit__P",Path,L,R] S.
func displayed h-mode, h-rule -> string.
displayed constant (h-op _ _ h-carrier) "hit__P" :- !.
displayed _ (h-op N Bs h-carrier) S :- !, call "hit__P" [{applied N {args Bs} }] S.
displayed constant (h-op _ _ (h-line L R)) S :- !,
  eqty {at-point "hit__on_" L} {at-point "hit__on_" R} S.
displayed _ Op S :- Op = h-op _ _ (h-line L R),
  over {path-at Op} {at-point "hit__on_" L} {at-point "hit__on_" R} S.
func method-binder h-mode, h-rule -> string.
method-binder Mode Op S :- Op = h-op N Bs _,
  cat ["(",{method N}," : ",{quantify Bs {displayed Mode Op} },")"] S.
func motive h-mode -> string.
motive dep S :- cat ["(hit__P : ",{carrier}," -> Type)"] S.
motive prop-valued S :- cat ["(hit__P : ",{carrier}," -> Prop)"] S.
motive constant "(hit__P : Type)".
func method-binders h-mode, list h-rule -> string.
method-binders M Ops S :- words [{motive M}|{std.map Ops (method-binder M)}] S.
func methods list h-rule -> list string.
methods Ops Ns :- std.map Ops (r\ m\ method {rule-name r} m) Ns.

% Typecheck the abstract algebra in the caller's environment. This binds
% every introduction in declaration order and resolves external names before
% implementation modules and auxiliary constants exist.
func abstract-intro string, h-rule -> string.
abstract-intro H (h-op N Bs R) S :-
  if (R = h-carrier) (Ty = H)
    (R = h-line L Rt, Ty = {call "@HoTTM.Foundation.Equality.eq" [H,{render L},{render Rt}]}),
  cat ["(",N," : ",{quantify Bs Ty},")"] S.
func algebra-type string, list h-binder, list h-rule -> string.
algebra-type H Ps Ops S :- words ["forall",{binders Ps},{cat ["(",H," : Type)"]},
  {words {std.map Ops (abstract-intro H)} },",",H] S.

% Quiver realization. Each telescope becomes a constructor of an ordinary
% label type. Domain and codomain are the two endpoint substitutions.
func icon h-rule -> string.
icon (h-op N _ h-carrier) I :- I is "hit__obj_" ^ N.
icon (h-op N _ (h-line _ _)) I :- I is "hit__arrow_" ^ N.
func label-decl string, h-rule -> string.
label-decl Label (h-op N Bs R) S :-
  words ["|",{icon (h-op N Bs R)},":",{quantify Bs {applied Label []} }] S.
func labels string, list h-rule -> string.
labels Label Ops S :- parameters Ps,
  words ["Inductive",Label,{binders Ps},": Type@{hit__h} :=",{words {std.map Ops (label-decl Label)} }] S.
func pattern h-rule -> string.
pattern Op S :- Op = h-op _ Bs _, parameters Ps,
  std.map Ps (_\ r\ r = "_") Wilds,
  words ["|" ,{cat ["@",{icon Op}]}|{std.append Wilds {args Bs} }] S.
func cases string, string, list h-rule, (func h-rule -> string) -> string.
cases Scrut Return Ops Branch S :-
  std.map Ops (op\ b\ words [{pattern op},"=>",{Branch op}] b) Branches,
  words ["match",Scrut,"as hit__i return",Return,"with",{words Branches},"end"] S.
func endpoint-label bool, h-rule -> string.
endpoint-label Left (h-op _ _ (h-line L R)) S :-
  if (Left = tt) (at-point "hit__obj_" L S) (at-point "hit__obj_" R S).

% Declarations are closed Rocq sentences before the outer vernacular
% executor installs them. Every public definition carries all parameters.
func def string, string, string, string -> string.
def N Bs Ty Body S :- parameters Ps,
  words ["Definition",N,{words {std.map Ps (named-binder "{" "}")} },Bs,":",Ty,":=",Body] S.
func realization string, list string -> string.
realization F As S :-
  % The carrier selects the realization level. Terms at that carrier infer it.
  if (F = "FreeEqualityGroupoid") (U = "@{hit__h hit__h hit__h}") (U = ""),
  cat ["@HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid.",F,U] Head,
  call Head [{applied "hit__quiver" []}|As] S.
func label-map string, bool, list h-rule -> string.
label-map N Left Paths S :- V = {applied "hit__Obj" []}, E = {applied "hit__Arrow" []},
  def N {cat ["(hit__a : ",E,")"]} V {cases "hit__a" V Paths (endpoint-label Left)} S.
func quiver-decl -> string.
quiver-decl S :- def "hit__quiver" "" "HoTTM.Foundation.Quiver.QuiverM.QuiverM@{hit__h hit__h}"
  {call "HoTTM.Foundation.Quiver.QuiverM.make"
     [{applied "hit__Obj" []},{applied "hit__Arrow" []},{applied "hit__dom" []},{applied "hit__cod" []}]} S.
func carrier-decl -> string.
carrier-decl S :- carrier-name H, parameters Ps,
  words ["Definition",H,{binders Ps},":=",{realization "FreeEqualityGroupoid" []}] S.
func introduction h-rule -> string.
introduction Op S :- Op = h-op N Bs R, Lab = {applied {icon Op} {args Bs} },
  if (R = h-carrier) (Ty = {carrier}, Body = {realization "obj" [Lab]})
    (R = h-line L Rt, Ty = {eqty {at-point "" L} {at-point "" Rt} }, Body = {realization "mor" [Lab]}),
  def N {binders Bs} Ty Body S.

func method-at h-rule -> string.
method-at (h-op N Bs _) S :- call {method N} {args Bs} S.
func fiber string -> string.
fiber V S :- call "hit__P" [{realization "obj" [V]}] S.
func obj-method list h-rule -> string.
obj-method Pts S :- V = {applied "hit__Obj" []},
  def "hit__obj_method" {words [{method-binders dep Pts},{cat ["(hit__o : ",V,")"]}]}
    {fiber "hit__o"} {cases "hit__o" {fiber "hit__i"} Pts method-at} S.
func obj-method-at list h-rule, string -> string.
obj-method-at Pts V S :- applied "hit__obj_method" ["hit__P"|{std.append {methods Pts} [V]}] S.
func mor-method-type list h-rule, string -> string.
mor-method-type Pts I S :- over {realization "mor" [I]}
  {obj-method-at Pts {applied "hit__dom" [I]} } {obj-method-at Pts {applied "hit__cod" [I]} } S.
func mor-method list h-rule, list h-rule -> string.
mor-method Pts Paths S :- E = {applied "hit__Arrow" []},
  def "hit__mor_method" {words [{method-binders dep {std.append Pts Paths} },{cat ["(hit__a : ",E,")"]}]}
    {mor-method-type Pts "hit__a"} {cases "hit__a" {mor-method-type Pts "hit__i"} Paths method-at} S.

func elim-name h-mode -> string.
elim-name M S :- scheme-prefix Prefix, if (M = dep) (S is Prefix ^ "rect")
  (if (M = constant) (S is Prefix ^ "rec") (S is Prefix ^ "ind")).
func beta-name h-mode, h-rule -> string.
beta-name M Op S :- cat [{elim-name M},"_beta_",{rule-name Op}] S.
func lift-method h-rule -> string.
lift-method Op S :- Op = h-op _ Bs (h-line L _),
  T = {call "HoTTM.Foundation.Equality.transportconst" [{path-at Op},{at-point "hit__on_" L}]},
  abstract Bs {call "HoTTM.Foundation.Equality.Eq.concat" [T,{method-at Op}]} S.
func rect-args h-mode, list h-rule, list h-rule -> list string.
rect-args constant Ps Es [Mot|Ms] :- !, Mot = {cat ["(fun _ : ",{carrier}," => hit__P)"]},
  std.append {methods Ps} {std.map Es lift-method} Ms.
rect-args _ Ps Es ["hit__P"|Ms] :- std.append {methods Ps} {methods Es} Ms.
func quiver-methods list h-rule, list h-rule -> list string.
quiver-methods Ps Es ["hit__P",V,E] :-
  V = {applied "hit__obj_method" ["hit__P"|{methods Ps}]},
  E = {applied "hit__mor_method" {rect-args dep Ps Es} }.
func elimination h-mode, list h-rule, list h-rule -> string.
elimination M Ps Es S :-
  if (M = dep) (Body = {realization "FreeEqualityGroupoid_rect" {quiver-methods Ps Es} })
               (Body = {applied {elim-name dep} {rect-args M Ps Es} }),
  if (M = constant) (Ty = {cat [{carrier}," -> hit__P"]})
               (Ty = {cat ["forall hit__x : ",{carrier},", hit__P hit__x"]}),
  def {elim-name M} {method-binders M {std.append Ps Es} } Ty Body S.
func computation h-mode, list h-rule, list h-rule, h-rule -> string.
computation M Ps Es Op S :- Op = h-op _ Bs R, Ops = {std.append Ps Es},
  Self = {applied {elim-name M} ["hit__P"|{methods Ops}]}, Data = {method-at Op}, At = {path-at Op},
  if (R = h-carrier)
    (L = {call Self [At]}, Body = {call "HoTTM.Foundation.Equality.refl" [Data]})
    (if (M = constant)
        (L = {call "HoTTM.Foundation.Equality.ap" [Self,At]},
         B = {applied {beta-name dep Op} {std.append {rect-args M Ps Es} {args Bs} } },
         R = h-line Source _,
         T = {call "HoTTM.Foundation.Equality.transportconst" [At,{at-point "hit__on_" Source}]},
         Lower = {call "HoTTM.Foundation.DependentEquality.lower_beta" [Self,At]},
         Law = {call "HoTTM.Foundation.Equality.Eq.concat" [{call "HoTTM.Foundation.Equality.Eq.inv" [Lower]},B]},
         Body = {call "HoTTM.Foundation.Equality.Eq.lcancel" [T,Law]})
        (if (M = dep) (A = "HoTTM.Foundation.DependentEquality.apd@{hit__k hit__k hit__k}")
                       (A = "HoTTM.Foundation.DependentEquality.apd"),
         L = {call A [Self,At]},
         if (M = dep)
           (Body = {realization "FreeEqualityGroupoid_compt1" {std.append {quiver-methods Ps Es} [{applied {icon Op} {args Bs} }]} })
           (Body = {applied {beta-name dep Op} {std.append {rect-args M Ps Es} {args Bs} } }))),
  Name = {beta-name M Op},
  if (M = dep, R = h-line _ _) (Decl = {cat [Name,"@{hit__k +}"]}) (Decl = Name),
  def Decl {words [{method-binders M Ops},{binders Bs}]} {eqty L Data} Body S.
func interface h-mode, list h-rule, list h-rule -> list string, list string.
interface M Ps Es [D|Bs] [N|Ns] :- elimination M Ps Es D, elim-name M N, Ops = {std.append Ps Es},
  std.map Ops (computation M Ps Es) Bs, std.map Ops (beta-name M) Ns.

pred hit-generate i:string, i:string, i:list h-binder, i:list h-constructor,
  o:string, o:list string, o:list string, o:list string.
hit-generate N Prefix Params Ctors Algebra Commands Public Inspect :-
  signature N Params Ctors Ps Es,
  if (Es = []) (coq.error "This HIT backend expects at least one path constructor.") true,
  (parameters Params => carrier-name N => scheme-prefix Prefix =>
    (Ops = {std.append Ps Es}, algebra-type N Params Ops Algebra,
     interface dep Ps Es D Ds, interface prop-valued Ps Es I Is, interface constant Ps Es R Rs,
     std.flatten [[{labels "hit__Obj" Ps},{labels "hit__Arrow" Es},
        {label-map "hit__dom" tt Es},{label-map "hit__cod" ff Es},{quiver-decl},{carrier-decl}],
        {std.map Ops introduction},[{obj-method Ps},{mor-method Ps Es}],D,I,R] Commands,
     std.flatten [[N],{std.map Ops rule-name},Ds,Is,Rs] Public,
     std.flatten [["hit__Obj","hit__Arrow","hit__dom","hit__cod","hit__quiver","hit__obj_method","hit__mor_method"],
        {std.map Ops icon},Public] Inspect)).
}}.

Declare ML Module "HoTTM.hits".
