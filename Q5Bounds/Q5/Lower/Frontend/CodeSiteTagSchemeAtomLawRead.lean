import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawSlot
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundTag

/-! # Variable values agree on either of the schema scanner's allowed intervals

For a retained index the two variables may have different code slots.
Uniqueness of the variable code allows the near-index proof to be
transported to the actual right code. The far interval already quantifies
over both codes.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf K get pad ap carry fit)
open Source.Forcing.Arithmetic.Test (tagged)
open Probe.Logic.Special.Alignment (atBound same sameMap sameSize)
open MP.Witness.Reach (Base)
variable {n : Nat} {Γ : List (HF.Formula n)} {r s t T h u v i j a b : Fin n} {k : Bool}

private theorem near (A : Base Γ) (code : Pf Γ (.eq b a) 501000)
    (h : Pf Γ (same T s t a a) 95) :
    Pf Γ (same T s t a b) 502000 := by
  have agreement : Order.AtRank.Agree Strong.K Γ (atSlot a) (atSlot b) 501005 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) A.eq code,pad code (by decide)⟩
    intro z
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have trans := Order.AtRank.congr A.eq (same T.succ s.succ t.succ a.succ 0)
    (by rw [sameSize];decide) _ _ agreement (by decide)
  rw [sameMap,sameMap,sameSize] at trans
  exact pad (ap trans h) (by decide)

private theorem readAtSlot (A : Base Γ) (p : Pf Γ (halves k T s t r u v) 64)
    (slot : Slot Γ k r u v i j) (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (tb : Pf Γ (tagged 0 b j) 0) :
    Pf Γ (same T s t a b) 502000 := by
  have sz := fit ((halvesSize k T s t r u v).trans (by decide))
  rcases slot with ⟨low,e⟩ | ⟨high,h⟩
  · have c := Unary.Lookup.boundCodeSame A tb (pad ta (by decide)) e
    exact near A c (atBound (p.left sz) low na ta)
  · exact pad (pairRead (farRead (p.right sz) ni high h) na nb ta tb) (by decide)

theorem Slot.read (slot : Slot Γ k r u v i j) (A : Base Γ)
    (p : Pf Γ (halves k T s t r u v) 64)
    (ni : Pf Γ (number i) 512)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512)
    (ta : Pf Γ (tagged 0 a i) 36) (tb : Pf Γ (tagged 0 b j) 36) :
    Pf Γ (same T s t a b) (512+502000) := by
  let Δ := [number i, number a, number b, tagged 0 a i, tagged 0 b j] ++ Γ
  have u' : Force.extend id Γ Δ :=
    fun _ h => List.mem_append_right _ (Force.sameContext Γ _ h)
  have run := readAtSlot (T:=T) (s:=s) (t:=t) (a:=a) (b:=b) (A.map u')
    (p.weaken (fun _ h => List.mem_append_right _ h)) (slot.map u')
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  apply run.supplyAll le_rfl
  intro y hy
  simp only [Δ,List.cons_append,List.nil_append,List.mem_cons] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | h
  · exact ni
  · exact na
  · exact nb
  · exact pad ta (by decide)
  · exact pad tb (by decide)
  · exact get h

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
