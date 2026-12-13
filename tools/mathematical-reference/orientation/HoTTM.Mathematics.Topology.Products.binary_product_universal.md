# Maps into a product space

The component maps of $f$ are the composites with the two projections. Continuity of both components characterizes continuity into the binary product topology, just as for ordinary topological spaces. [Stacks Project, §5.14](https://stacks.math.columbia.edu/tag/08ZS)

```tikz
\usepackage{tikz-cd, amsmath, amsfonts, amssymb}
\begin{document}
\begin{tikzcd}
& W \arrow[dl,"\mathrm{pr}_1\circ f"'] \arrow[d,"f"] \arrow[dr,"\mathrm{pr}_2\circ f"] & \\
X & X\times Y \arrow[l,"\mathrm{pr}_1"] \arrow[r,"\mathrm{pr}_2"'] & Y
\end{tikzcd}
\end{document}
```
