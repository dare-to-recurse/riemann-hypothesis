import ERH.HeckeEquivalence

open TauCeti.GlobalNumberFields

namespace ERH

example (h : ∀ (K : Type) [Field K] [NumberField K], DedekindZetaZerosOnLine K)
    {𝔪 : Modulus ℚ} (η : RayClassCharacter 𝔪) :
    HasHeckeContinuation η ∧ TauCeti.HeckeGRH η :=
  heckeGRH_of_forall_dedekindZetaZerosOnLine h η

#check @heckeGRH_iff_strip_zeros
#check @forall_finiteOrderHeckeGRH_iff_forall_extendedRiemannHypothesis
#check @finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine
#check @dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH
#check @forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine
#check @extendedRiemannHypothesis_of_forall_dedekindZetaZerosOnLine
#check @heckeGRH_of_forall_dedekindZetaZerosOnLine
#check @heckeGRH_primitiveRayCharacter_of_forall_dedekindZetaZerosOnLine

#print axioms heckeGRH_iff_strip_zeros
#print axioms forall_finiteOrderHeckeGRH_iff_forall_extendedRiemannHypothesis
#print axioms finiteOrderHeckeGRH_of_forall_dedekindZetaZerosOnLine
#print axioms dedekindZetaZerosOnLine_of_forall_finiteOrderHeckeGRH
#print axioms forall_finiteOrderHeckeGRH_iff_forall_dedekindZetaZerosOnLine
#print axioms extendedRiemannHypothesis_of_forall_dedekindZetaZerosOnLine
#print axioms heckeGRH_of_forall_dedekindZetaZerosOnLine
#print axioms heckeGRH_primitiveRayCharacter_of_forall_dedekindZetaZerosOnLine

end ERH
