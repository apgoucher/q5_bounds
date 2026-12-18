import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsCore
/-! # One set of successor witnesses for both slot checks

Generate d+1, d+2 and d+3 once. The two expression trees recover their
designated endpoints, whichever of the two external shifts is used.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Offset
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open MP.Witness.Reach (Base)
open DecoderArithmetic.Values (num succMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {goal : MatrixEval.P} {y d₁ d₂ d₃ : Fin n} {k : Bool}

private theorem withEnd {a j : Nat} {x : Fin n} {α : E}
    (A : Base Γ) (h : Tree Γ st.slots ρ st.reg α x a)
    (e : Steps Γ x y j) (ny : AddSeed.Pf Γ (number y) 512) (hj : j ≤ 3)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (MatrixEval.Table.plus α (.lit j)) (g y) (a+1) →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+20000) := by
  intro sz
  refine withTree (st:=st) (d:=d) A h e ny hj sz ?_
  intro o Θ g i t
  exact mapped (go i t) sz

private theorem withBounds (A : Base Γ) (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (n₁ : AddSeed.Pf Γ (number d₁) 512) (n₂ : AddSeed.Pf Γ (number d₂) 512)
    (n₃ : AddSeed.Pf Γ (number d₃) 512)
    (s₁ : AddSeed.Pf Γ (successor y d₁) 0) (s₂ : AddSeed.Pf Γ (successor d₁ d₂) 0)
    (s₃ : AddSeed.Pf Γ (successor d₂ d₃) 0) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (near k) (if k then g d₂ else g d₁) 5 →
      Tree Θ st.slots (g ∘ ρ) st.reg farEnd (g d₃) 4 →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+60000) := by
  have z := Steps.zero dep.numeric
  have l : Steps Γ y (if k then d₁ else y) (if k then 1 else 0) := by
    cases k
    · exact z
    · exact z.next s₁
  have n : AddSeed.Pf Γ (number (if k then d₁ else y)) 512 := by
    cases k
    · exact dep.numeric
    · exact n₁
  have r : Steps Γ (if k then d₁ else y) (if k then d₂ else d₁) 1 := by
    cases k
    · exact z.next s₁
    · exact (Steps.zero n₁).next s₂
  have n' : AddSeed.Pf Γ (number (if k then d₂ else d₁)) 512 := by
    cases k
    · exact n₁
    · exact n₂
  refine withEnd (d:=d+40000) A dep l n (by split <;> decide) ?_
  intro o Θ g i t
  refine withEnd (d:=d+20000) (A.map i) t (r.map i) (num i n') (by decide) ?_
  intro b Ξ f u v
  let e := Force.comp i u
  refine withEnd (d:=d) (A.map e) (dep.map e)
    ((((z.next s₁).next s₂).next s₃).map e) (num e n₃) (by decide) ?_
  intro b' Ξ' f' u' w
  refine go (Force.comp e u') ?_ w
  cases k <;> exact v.map u'

theorem withThree (A : Base Γ) (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (ny : AddSeed.Pf Γ (number y) 0) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ d₁ d₂ d₃, Strong.Pf Θ (successor (g y) d₁) 0 →
      Strong.Pf Θ (successor d₁ d₂) 0 → Strong.Pf Θ (successor d₂ d₃) 0 →
      Tree Θ st.slots (g ∘ ρ) st.reg (near k) (if k then d₂ else d₁) 5 →
      Tree Θ st.slots (g ∘ ρ) st.reg farEnd d₃ 4 →
      Fits Θ (st.view (g ∘ ρ) goal) d) : Fits Γ (st.view ρ goal) (d+63000) := by
  refine successorAt (d:=d+62000) A ny ?_
  intro o₁ Θ₁ g₁ i d₁ n₁ s₁
  refine successorAt (d:=d+61000) (A.map i) n₁ ?_
  intro o₂ Θ₂ g₂ j d₂ n₂ s₂
  let ij := Force.comp i j
  refine successorAt (d:=d+60000) (A.map ij) n₂ ?_
  intro o₃ Θ₃ g₃ h d₃ n₃ s₃
  let e := Force.comp ij h
  let jh := Force.comp j h
  have s := succMap jh s₁
  have t := succMap h s₂
  refine withBounds (d:=d) (A.map e) (dep.map e) (AddSeed.pad (num jh n₁) (by decide))
    (AddSeed.pad (num h n₂) (by decide)) (AddSeed.pad n₃ (by decide)) s t s₃ k ?_
  intro o Θ g u left right
  exact go (Force.comp e u) _ _ _ ((succMap u s).enlarge (by decide) le_rfl)
    ((succMap u t).enlarge (by decide) le_rfl) ((succMap u s₃).enlarge (by decide) le_rfl) left right

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Offset
end
