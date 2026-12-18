import Q5Bounds.Q5.Lower.Frontend.CodePatchBuild

/-! # Updating a functional graph from one bounded separation instance

The pure deduction has height 861. The ground equality, pairing and
union proofs are already available. Supplying separation at height 16323
gives the graph update at 17184 and addition at a successor at 18434.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

def assumptions := RawSeparate.sepF P :: PureZFCore.sentence .union :: AddSeed.theory

private theorem baseLaws : Basis assumptions :=
  ⟨(AddSeed.env.push (PureZFCore.sentence .union)).push (RawSeparate.sepF P),
    .tail _ List.mem_cons_self, List.mem_cons_self⟩

theorem purePatch : Pf assumptions patchF 861 := by
  have k := baseLaws.fresh.fresh.fresh.push (functional 2)
  have u := k.build (g:=2) (get List.mem_cons_self) 1 0
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,functionalDepth,AddAdvance.patchDepth,K,cap]
  decide

private theorem supply (sep : Fact start (RawSeparate.sepF P) 16323) :
    Supply start Fin.elim0 assumptions cap 16323 := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact sep
  rcases List.mem_cons.mp hp with rfl | hp
  · exact unionAtSetup.enlarge (by decide) (by decide)
  exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)

theorem update (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start patchF 17184 :=
  purePatch.transport le_rfl (supply sep)

theorem priced (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start advanceF 18434 :=
  AddAdvance.priced (d:=14200)
    (AddAdvance.Cycle.asymmetry.enlarge (by decide) le_rfl) (update sep)

theorem bySeparation (sep : Fact start (RawSeparate.sepF P) 16323) :
    Fact start advanceF cap :=
  AddAdvance.Cycle.byPatch ((update sep).enlarge le_rfl (by decide))

end Q5Bounds.Frontend.SetProof.Patch
end
