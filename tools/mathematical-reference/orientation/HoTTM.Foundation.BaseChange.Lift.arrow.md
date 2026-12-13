# Lifts with fixed endpoints

A lift is an arrow $q$ together with an equality from its image to $p$. The diagram is a point fibre of the map on hom-types. Its definition supplies neither existence nor uniqueness of a lift. [Stacks Project, fibre products](https://stacks.math.columbia.edu/tag/001U)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
\mathrm{Lift.arrow}(F,p) \arrow[r,"\mathrm{Fiber.point}"] \arrow[d] & E(x,y) \arrow[d,"F_1"] \\
1 \arrow[r,"p"'] & G(F_0 x,F_0 y)
\end{tikzcd}
\end{document}
```
