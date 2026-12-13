# Successive base change

A point over $t$ consists of $x$ and an equality $u(v(t))=f(x)$. Reindexing sends it to the point over $v(t)$ with the same $x$ and the same equality. This gives the outer rectangle in the pullback pasting law. [Stacks Project, fibre products](https://stacks.math.columbia.edu/tag/001U)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
T\times_Z X \arrow[r,"\mathrm{reindex}"] \arrow[d] & Y\times_Z X \arrow[r] \arrow[d] & X \arrow[d,"f"] \\
T \arrow[r,"v"'] & Y \arrow[r,"u"'] & Z
\end{tikzcd}
\end{document}
```
