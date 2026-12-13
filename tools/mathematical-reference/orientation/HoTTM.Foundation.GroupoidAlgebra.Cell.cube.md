# The six faces of a cube

The subscripts give the fixed coordinates while the indicated coordinate varies. The front face is $ij0$ and the back face is $ij1$. The cube compares the composites of face witnesses along $123\to213\to231\to321$ and $123\to132\to312\to321$. Commutativity of the six faces alone leaves this comparison open.

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}[row sep=1.55em,column sep=1.8em]
& e \arrow[rr,"i_{01}"] \arrow[dd,"j_{01}" description,crossing over] && f \arrow[dd,"j_{11}"] \\
a \arrow[rr,"i_{00}" near start] \arrow[ur,"k_{00}"] \arrow[dd,"j_{00}"'] && b \arrow[ur,"k_{10}"'] \arrow[dd,"j_{10}"] & \\
& g \arrow[rr,"i_{11}" description,crossing over] && h \\
c \arrow[rr,"i_{10}"'] \arrow[ur,"k_{01}"] && d \arrow[ur,"k_{11}"'] &
\end{tikzcd}
\end{document}
```
