# Marked four-point lines in Erdős problem 101

English research notes for the November 2026 Left to Solve event. The assigned statement is [Erdos101.erdos_101.R1.H1](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1). It asks whether many marked points with many four-point lines force a fixed positive proportion of the marked points onto a curve of uniformly bounded degree. That general implication remains open.

| File | Result |
| --- | --- |
| [Thirteen_Points.md](Thirteen_Points.md) | At most three of thirteen real points with no five collinear can lie on four quadruple lines each. The proof classifies the equality case and quotes the published orchard number. |
| [QuarticPencils.md](QuarticPencils.md) | For quartic graphs on an arithmetic progression, an Eisenstein norm bounds the number of quadruple lines through a prescribed point. A rational construction explains the role of progression length. |
| [MarkedIncidences.md](MarkedIncidences.md) | Marked-pair counting and Melchior's inequality restrict the possible density of quadruple lines when the marked points constitute a large fraction of the configuration. |
| [MarkedPencilDesign.md](MarkedPencilDesign.md) | A finite-field construction shows why incidence counting in abstract linear spaces alone cannot give a strict improvement of the one-third pencil threshold. |

Each note identifies which claims are proved in Lean and which use a written mathematical argument. The sibling Lean files can be run separately with Lean 4.33.1 and its matching Mathlib. The finite integer witness in Grid101.lean needs only Lean's standard library. Sources and previous event contributions are identified in the individual notes.
