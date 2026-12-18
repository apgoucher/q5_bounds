import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitBase

/-! # Reading the body row for an axiom at depth zero

The second component of the parameter pair is the literal zero.
Register 16 remains available for the body code throughout the read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
open Probe.Logic.Special.Counter (Known)

namespace Emit

def key (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (.lit 0) : E)

theorem labelMap {o j} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}
    (e : Force.extend g Γ Θ) (a : AddSeed.Pf Γ (numeralF y j) 0) :
    AddSeed.Pf Θ (numeralF (g y) j) 0 := by
  have h := DecoderArithmetic.Values.carry e a
  rw [Line.rename_num] at h
  exact h

private theorem known (s : Stamp Γ k x y i h w t z)
    (zero : AddSeed.Pf Γ (numeralF y 0) 0) (pos : Register st ρ 15 x) :
    Known Γ st.slots ρ st.reg (key k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (s.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg pos) (Known.lit (zero.enlarge (by decide) (by decide)) (by decide))
      (s.inner.enlarge (by decide) (by decide)))
    (s.outer.enlarge (by decide) (by decide))) (by decide)

private theorem input (s : Stamp Γ k x y i h w t z)
    (zero : AddSeed.Pf Γ (numeralF y 0) 0) (pos : Register st ρ 15 x) :
    Input Γ st ρ (key k) t := by
  refine ⟨AddSeed.pad s.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨known (s.map e) (labelMap e zero) (pos.map g),?_⟩
  intro b Ξ f j a
  exact known ((s.map e).map j) (labelMap j (labelMap e zero))
    (((pos.map g).map f).push a (by decide))

def antecedent (k : Bool) : MatrixEval.P :=
  testBody (if k then 1 else 0) (.lit 0) (.var 16) (.var (if k then 17 else 16))

theorem read {goal : MatrixEval.P} (a : Placed Γ G Λ S st ρ L r R l M c v)
    (s : Stamp Γ k x y i h w t z) (zero : AddSeed.Pf Γ (numeralF y 0) 0)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (body k (S 2) (S 4) (S 3) y p (if k then q else p)) 120 →
      Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (antecedent k) goal)) (max d (2^232+25000)+6) := by
  have ax : Input Γ st ρ (.var 16) p :=
    Input.reg (.reg rx (AddSeed.pad np (by decide))) (by decide)
  have ay : Input Γ st ρ (.var (if k then 17 else 16)) (if k then q else p) := by
    cases k
    · exact ax
    · exact Input.reg (.reg ry (AddSeed.pad nq (by decide))) (by decide)
  refine a.premise false (input s zero pos) ax ay ?_
  intro Θ e child
  let u := s.map e
  exact go e (fromBodyRow (k:=k) (u.bit.enlarge (by decide) le_rfl)
    (u.outer.enlarge (by decide) le_rfl) (u.inner.enlarge (by decide) le_rfl) child)

end Emit
end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
