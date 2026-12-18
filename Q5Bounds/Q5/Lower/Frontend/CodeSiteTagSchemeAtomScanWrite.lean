import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLaw

/-! # Issuing equality and membership in the common schema table

The two calls of the expression generator can extend the context. Keep
both interval certificates and the paired write address in that same
context when passing the two literal parses to the semantic test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Probe.Logic.Special.Counter (Exact Generate)
open Strong (Pf pad carry)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v x y i h w t z d1 d2 d3 x₁ x₂ y₁ y₂ : Fin n} {k : Bool}

theorem write (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : Term.law ∈ Λ) (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3)
    (one : Pf Γ (successor y d1) 0) (two : Pf Γ (successor d1 d2) 0)
    (three : Pf Γ (successor d2 d3) 0)
    (first : Slot Γ k d1 d2 d3 x₁ y₁) (second : Slot Γ k d1 d2 d3 x₂ y₂)
    (rel : Bool) :
    Fits Γ (st.view ρ (writeBody (if k then 1 else 0) (test rel 17 19) (test rel 18 20)))
      (2^238) := by
  intro sz
  have left : Generate Γ st ρ (test rel 17 19) 4 (if rel then 23500 else 20700) := tree rel (st:=st) a₁ a₂
  refine pad (Generate.atValue (d:=2^237+24000) left run.book.basis sz ?_)
    (by split <;> decide)
  intro o Θ g j a ha
  have right : Generate Θ st (g ∘ ρ) (test rel 18 20) 4 (if rel then 23500 else 20700) := tree rel (st:=st) (b₁.map j) (b₂.map j)
  refine pad (Generate.atValue (d:=2^237) right (run.book.basis.map j)
    (by rw [depth_rename];exact sz) ?_) (by split <;> decide)
  intro b Ξ f u q hq
  let e := Force.comp j u
  have s := run.map e
  obtain ⟨_,_,vl,ta,tb⟩ := parse rel (ha.map u) (a₁.map e) (a₂.map e)
  obtain ⟨_,_,vr,tc,td⟩ := parse rel hq (b₁.map e) (b₂.map e)
  have agreement := stepAtom (k:=k) (op:=if rel then 2 else 3)
    (d1:=f (g d1)) (d2:=f (g d2)) (d3:=f (g d3)) (z:=f (g y)) s.book paid (carry e one) (carry e two) (carry e three)
    (first.map e) (second.map e)
    ((a₁.map e).numeric.enlarge (by decide) le_rfl)
    ((a₂.map e).numeric.enlarge (by decide) le_rfl)
    (by split <;> simp) vl vr ta tb tc td
  have out := s.transfer (p.map e) (pos.map e) (dep.map e)
    ((ha.map u).tree.raise (by decide)) (hq.tree.raise (by decide))
    (safe rel (by decide) (by decide)) (safe rel (by decide) (by decide)) agreement
  rw [Line.rename_comp]
  exact mapped (g:=f ∘ g) (out.pad (by decide)) sz

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.AtomScan
end
