(* The 36 paired classes and contravariant domain rule of Trocq.
   Shared by the native Gallina generator and proof-time elaboration. *)
type strength = Zero | One | Into | Out | Both | Coherent
let levels = [Zero; One; Into; Out; Both; Coherent]
let string = function
  | Zero -> "0" | One -> "1" | Into -> "2a" | Out -> "2b" | Both -> "3" | Coherent -> "4"
let suffix (m,n) = string m ^ string n
let param c = "Param" ^ suffix c
let all = List.concat_map (fun m -> List.map (fun n -> m,n) levels) levels

let domain dependent (m,n) =
  let need = if dependent then function
    | Zero -> Zero | One | Out -> Into | Into | Both | Coherent -> Coherent
  else function Into -> Out | Out -> Into | x -> x in
  need n, need m

let strong = function Out | Both | Coherent -> true | _ -> false
let weaker = function
  | Zero -> [] | One -> [Zero] | Into | Out -> [One]
  | Both -> [Into;Out] | Coherent -> [Both]


(* The join of demands made by different uses of a shared type variable.
   The two class-2 witnesses are incomparable. *)
let join a b = match a,b with
  | Coherent,_ | _,Coherent -> Coherent
  | Both,_ | _,Both | Into,Out | Out,Into -> Both
  | Into,_ | _,Into -> Into
  | Out,_ | _,Out -> Out
  | One,_ | _,One -> One
  | Zero,Zero -> Zero

let combine (m,n) (p,q) = join m p,join n q
