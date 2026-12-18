import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSmaller

/-! # Reusing the registered lookup separations in a verifier row

Logical rules may have to construct satisfaction histories above the
premise code. Bring the same separation instances used in the site
proof into the row, keeping the arithmetic part as a suffix.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open CodeInduction
open DecoderArithmetic (Closed unpair)
open MP.Witness.Reach (Base)
open private Input.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

abbrev lookupLaws := Search.Reflection.Operation.Forward.Joint.Lookup.rows
  (DecoderLookup.tests ++ [DecoderLookup.mpTest])

theorem lookupSplit : lookupLaws = DecoderLookup.laws ++ MP.laws := by
  unfold lookupLaws MP.laws Search.Reflection.Operation.Forward.Joint.Lookup.rows
    DecoderLookup.laws
  rw [List.map_append,List.append_assoc]

theorem includeMP : ∀ p ∈ MP.laws, p ∈ lookupLaws :=
  lookupSplit.symm ▸ (fun _ h => List.mem_append_right DecoderLookup.laws h :
    ∀ p ∈ MP.laws, p ∈ DecoderLookup.laws ++ MP.laws)

theorem includeOld : ∀ p ∈ rowOf MP.laws, p ∈ rowOf lookupLaws := by
  intro p i
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp i
  exact List.mem_map_of_mem (includeMP u h)

theorem lookupClosed : ∀ u ∈ lookupLaws, Order.closed 17 u ∈ tableOf lookupLaws := by
  intro u j
  have s := Input.openedAt (rowOf lookupLaws) _ (List.mem_map_of_mem j)
  rw [Input.liftClosed] at s
  have w := Recognize.into (Row.opened (rowOf lookupLaws)) 7 Recognize.fields _ s
  rw [Input.liftClosed] at w
  exact w

abbrev seeded := Order.closed 17 NumberSetup.seed :: tableOf lookupLaws

theorem lookupTight : Base seeded ∧ Strong.Pf seeded (Order.closed 17 unpair) (2^225) := by
  have cl : ∀ u ∈ NumberSetup.seed :: MP.laws, Order.closed 17 u ∈ seeded := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|j
    · exact List.mem_cons_self
    exact .tail _ (lookupClosed u (includeMP _ j))
  have i : ∀ p ∈ DecoderArithmetic.Commutative.rowTheory 5, p ∈ rowOf MP.laws :=
    fun _ j => .tail _ (.tail _ j)
  have j : ∀ p ∈ Input.arithmetic 5, p ∈ rowOf MP.laws :=
    fun _ h => i _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))))
  obtain ⟨_,sep,_,C⟩ := Input.rowData j
  have e : Force.extend (fun _ => 0) (Input.augmented (rowOf MP.laws)) seeded := by
    intro p h
    change p ∈ (NumberSetup.seed :: MP.laws).map (Order.closed 5) at h
    obtain ⟨u,a,rfl⟩ := List.mem_map.mp h
    rw [Input.liftClosed]
    exact cl u a
  have B := (DecoderArithmetic.Commutative.rowFacts i).map e
  have b := DecoderArithmetic.Unpair.firstFromSets B.data.basis.env
  have a := DecoderArithmetic.Unpair.byInduction (d:=2^224) B.data.seed
    (DecoderArithmetic.Values.closedMap e (.tail _ sep))
    (AddSeed.pad b (by decide)) (DecoderArithmetic.Unpair.next B.data (C.map e) B.left)
  exact ⟨⟨B,cl⟩, a.enlarge (by decide) (by decide)⟩

theorem lookupData : Base seeded ∧ Closed seeded unpair :=
  ⟨lookupTight.1, Strong.pad lookupTight.2 (by decide)⟩

/-- The row's numerical unpairing law is reusable under every later
renaming, even when the slot being opened was introduced later. -/
theorem lookupSplitAt {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {a : Fin n}
    (i : Force.extend f seeded Γ) (num : Strong.Pf Γ (number a) 512) :
    Strong.Pf Γ (DecoderArithmetic.Unpair.hit a) (2^226) := by
  have h := Strong.carry i lookupTight.2
  rw [Input.liftClosed] at h
  change Strong.Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (DecoderArithmetic.Unpair.hit 0))))
    (2^225) at h
  have t := h.specialise a (by
    rw [price,GraphKit.depth,GraphKit.depth,DecoderArithmetic.Unpair.hitDepth,AddAdvance.numDepth]
    decide)
  rw [rename,Line.rename_number,DecoderArithmetic.Unpair.renameHit] at t
  exact Strong.pad (Strong.ap t num) (by decide)

theorem lookupBase : Base seeded := lookupData.1

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
