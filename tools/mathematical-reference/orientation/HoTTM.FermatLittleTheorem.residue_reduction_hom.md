# Reduction of residue rings

For $m\mid n$, reduction sends the class of $a$ modulo $n$ to its class modulo $m$. The indicated map preserves the ring operations. This is the quotient-ring map associated with $(n)\subseteq(m)$ in $\mathbb Z$. [Judson, Abstract Algebra, §16.5](https://math.libretexts.org/Bookshelves/Abstract_and_Geometric_Algebra/Abstract_Algebra%3A_Theory_and_Applications_%28Judson%29/16%3A_Rings/16.05%3A_Ring_Homomorphisms_and_Ideals)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
\mathbb Z \arrow[r,"\mathrm{residue}(n)"] \arrow[dr,"\mathrm{residue}(m)"'] & \mathrm{Residue}(n) \arrow[d,"\mathrm{residue\_reduction}(d)"] \\
& \mathrm{Residue}(m)
\end{tikzcd}
\end{document}
```
