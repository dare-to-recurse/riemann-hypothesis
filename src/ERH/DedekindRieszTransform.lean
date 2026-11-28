module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.RieszMellin
public import TauCeti.NumberTheory.LFunctions.Hecke.RieszRemainder

/-! # The Mellin transform of the first Dedekind Riesz remainder -/

public section

open Complex MeasureTheory Set
open TauCeti TauCeti.LFunctions

namespace ERH

variable (K : Type*) [Field K] [NumberField K]

/-- The first Dedekind Riesz remainder, with its Euler–Kronecker main term, has the
pole-subtracted Mellin integral on the half-plane of absolute convergence. -/
theorem integral_dedekindRieszRemainder_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Ioi (1 : ℝ), (1 : PrimitiveRayClassCharacter K).rieszRemainder y *
      (y : ℂ) ^ (-s - 1)) = rieszRemainderMellin (dedekindZetaC K) s := by
  simpa only [PrimitiveRayClassCharacter.rieszRemainder_one, ofReal_sub, ofReal_mul,
    ofReal_add, ofReal_one, mul_comm] using
    (integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow K hs).2

end ERH
