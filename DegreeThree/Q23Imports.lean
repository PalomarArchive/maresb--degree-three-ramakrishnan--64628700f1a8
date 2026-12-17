module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.LiStep
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Arch
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Volume
public import OAI.NumberTheory.Transcendence.Groups.RSys.Transport
public import OAI.NumberTheory.Transcendence.MumfordTate.G.SubTransport
public import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
public import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
public import OAI.NumberTheory.Transcendence.Proofs.CurvePeriodFoundations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-! The three assembly steps are those of Proofs.CommonPeriodFields in the pinned
openai/math sources (Apache-2.0, see OAI/LICENSE), lines 190–207
and 392–397. Use local names so the full assembly file can coexist with these. -/

@[expose] public section

theorem Q23.logSimplex :
    OAI.NumberTheory.Transcendence.Curves.Cobar.LogSimplexClasses :=
  @OAI.NumberTheory.Transcendence.Curves.Cobar.assemblyStepLogSimplexClasses
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogGammaInj.assembled)

theorem Q23.archPaths :
    OAI.NumberTheory.Transcendence.Curves.ArchPathRealization :=
  @OAI.NumberTheory.Transcendence.Curves.ArchPathRealization.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.IteratedComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveVanish.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.KunB.assembled)
    (@Q23.logSimplex)

theorem Q23.pathPairs :
    OAI.NumberTheory.Transcendence.Curves.PathConjugates :=
  @OAI.NumberTheory.Transcendence.Curves.PathConjugates.assemblyStep
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@Q23.archPaths)
