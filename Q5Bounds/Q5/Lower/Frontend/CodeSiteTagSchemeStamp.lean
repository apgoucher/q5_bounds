import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBoolean
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeIntro

/-! # The paired key used for transfer rows -/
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
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open DecoderArithmetic.Values (num)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

structure Stamp (Γ : List (HF.Formula n)) (k : Bool) (x y i h w t z : Fin n) : Prop where
  ni : AddSeed.Pf Γ (number i) 0
  empty : AddSeed.Pf Γ (numeralF i 0) 0
  nh : AddSeed.Pf Γ (number h) 0
  bit : AddSeed.Pf Γ (numeralF h (if k then 1 else 0)) 0
  nw : AddSeed.Pf Γ (number w) 0
  inner : AddSeed.Pf Γ (pairF x y w) 0
  nt : AddSeed.Pf Γ (number t) 0
  outer : AddSeed.Pf Γ (pairF h w t) 0
  nz : AddSeed.Pf Γ (number z) 0
  sum : AddSeed.Pf Γ (plus x y z) 0

private theorem mapLab (e : Force.extend g Γ Θ) (h : AddSeed.Pf Γ (numeralF x j) 0) :
    AddSeed.Pf Θ (numeralF (g x) j) 0 := by
  have b := DecoderArithmetic.Values.carry e h
  rw [Line.rename_num] at b
  exact b

private theorem mapPair (e : Force.extend g Γ Θ) (h : AddSeed.Pf Γ (pairF x y z) 0) :
    AddSeed.Pf Θ (pairF (g x) (g y) (g z)) 0 := by
  have b := DecoderArithmetic.Values.carry e h
  rw [Line.rename_pair] at b
  exact b

theorem Stamp.map (p : Stamp Γ k x y i h w t z) (e : Force.extend g Γ Θ) :
    Stamp Θ k (g x) (g y) (g i) (g h) (g w) (g t) (g z) :=
  ⟨num e p.ni,mapLab e p.empty,num e p.nh,mapLab e p.bit,
    num e p.nw,mapPair e p.inner,num e p.nt,mapPair e p.outer,num e p.nz,
    DecoderArithmetic.Unpair.plusMap e p.sum⟩

private theorem sumAt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      AddSeed.Pf Θ (number z) 0 → AddSeed.Pf Θ (plus (g x) (g y) z) 0 →
      Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400) := by
  intro size
  let P := st.view ρ goal
  let N := P.imp .bot
  let i := Force.addContext Γ N
  have no : Pf (N::Γ) .bot (d+1+3300) := by
    refine Probe.Logic.Special.Counter.add (d:=d+1) (A.map i)
      (num i nx) (num i ny) ?_
    intro Θ j nz pair
    let e := Force.comp i j
    have w := mapped (g:=Fin.succ) (ρ:=ρ) (go e 0 nz pair) size
    exact ap (carry j (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)) w
  apply no.impI.classical.enlarge _ (by omega)
  change depth P ≤ _ at size
  simp only [price,Strong.K,N,depth]
  omega

theorem withStamp (A : Base Γ) (k : Bool)
    (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ i h w t z,
      Stamp Θ k (g x) (g y) i h w t z → Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400+3400+3400+50000+50000) := by
  refine labelAt (st:=st) (ρ:=ρ) (goal:=goal) (d:=d+3400+3400+3400+50000) (j:=0) A (by decide) ?_
  intro o₁ Θ₁ g₁ e₁ i ni zero
  refine labelAt (st:=st) (ρ:=g₁ ∘ ρ) (goal:=goal) (d:=d+3400+3400+3400) (j:=if k then 1 else 0) (A.map e₁) (by split <;> decide) ?_
  intro o₂ Θ₂ g₂ e₂ h nh bit
  let j := Force.comp e₁ e₂
  refine pairAt (st:=st) (ρ:=g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d+3400+3400) (A.map j) (num j nx) (num j ny) ?_
  intro o₃ Θ₃ g₃ e₃ w nw inner
  let p := Force.comp j e₃
  refine pairAt (st:=st) (ρ:=g₃ ∘ g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d+3400) (A.map p) (AddSeed.pad (num e₃ nh) (by decide))
    (AddSeed.pad nw (by decide)) ?_
  intro o₄ Θ₄ g₄ e₄ t nt outer
  let q := Force.comp p e₄
  refine sumAt (st:=st) (ρ:=g₄ ∘ g₃ ∘ g₂ ∘ g₁ ∘ ρ) (goal:=goal) (d:=d) (A.map q) (num q nx) (num q ny) ?_
  intro o₅ Θ₅ g₅ e₅ z nz sum
  let u := Force.comp e₄ e₅
  let v := Force.comp e₃ u
  let b := Force.comp e₂ v
  have ni' := num b ni
  have zero' := mapLab b zero
  have nh' := num v nh
  have bit' := mapLab v bit
  have nw' := num u nw
  have inner' := mapPair u inner
  have nt' := num e₅ nt
  have outer' := mapPair e₅ outer
  have final := go (Force.comp q e₅) (g₅ (g₄ (g₃ (g₂ i)))) (g₅ (g₄ (g₃ h))) (g₅ (g₄ w)) (g₅ t) z
    ⟨ni',zero',nh',bit',nw',inner',nt',outer',nz,sum⟩
  exact final

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
