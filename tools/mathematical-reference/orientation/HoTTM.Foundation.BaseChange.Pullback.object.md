# The pullback of two maps

A cone supplies $g:T\to Y$, $h:T\to X$ and an equality $u(g(t))=f(h(t))$ for every $t$. The induced map retains that witness as its third coordinate. For sets this gives the usual fibre product. [Stacks Project, Definition 4.6.1](https://stacks.math.columbia.edu/tag/001U)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
T \arrow[rrd,bend left=12,"h"] \arrow[rdd,bend right=12,"g"'] \arrow[rd,dashed] & & \\
& Y\times_Z X \arrow[r] \arrow[d] & X \arrow[d,"f"] \\
& Y \arrow[r,"u"'] & Z
\end{tikzcd}
\end{document}
```
