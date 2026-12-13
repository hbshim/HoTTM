# The sequential cocone

At $x:X(n)$ the two legs into the colimit agree after following the transition $f(n)$. The declaration supplies that equality for the canonical legs. [Stacks Project, §4.14, colimits](https://stacks.math.columbia.edu/tag/002D)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
X(n) \arrow[rr,"f(n)"] \arrow[dr,"\mathrm{incl}(n)"'] & & X(n+1) \arrow[dl,"\mathrm{incl}(n+1)"] \\
& \mathrm{colimit} &
\end{tikzcd}
\end{document}
```
