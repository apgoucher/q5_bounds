import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCone
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionDense
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortLookup

/-! # Deciding all rows of one short sequence

The mixed lower bound for the *whole* sequence is obtained by
calling the same closure rule as at each earlier step. Its permitted
indices run up to κ, strictly above the prescribed length. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

def General (Γ : List (HF.Formula n)) (w v : Site n) (κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z p X F B T t, Pf Δ (Force.valid (v.map f) z) 512 →
    Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (cutF z (f κ) p) 512 →
    Short.Cone Δ (v.map f) z F → Pf Δ (checkAt X F) 512 → Pf Δ (checkAt t z) 512 →
    Short.Read Δ (w.map f) (v.map f) F (f κ) B →
    Short.Write Δ (w.map f) (v.map f) F (f κ) B →
    Short.Mix Δ (w.map f) p (f κ) X F B T t (f κ) (2^249)

def Covers (Γ : List (HF.Formula n)) (v : Site n) (z k o : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (v.map f) r) 512 → Pf Δ (edge (v.map f) r (f z)) 512 →
    Pf Δ (edge (v.map f) r (f k)) 512 → Pf Δ (edge (v.map f) r (f o)) (2^245)

def Marks (Γ : List (HF.Formula n)) (w v : Site n) (z h₀ a Y U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ j h, Pf Δ (.mem j (f a)) 24 → Pf Δ (Force.valid (w.map f) h) 512 →
      Pf Δ (edge (w.map f) h (f h₀)) (2^245) → ∀ {d : Nat},
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ k o J b, Pf Ξ (Force.valid (w.map (g ∘ f)) k) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) k (g h)) (2^245) →
        Pf Ξ (Force.valid (v.map (g ∘ f)) o) 512 →
        Pf Ξ (checkAt J (g j)) 512 →
        Pf Ξ (Atoms.EqLogic.active (v.map (g ∘ f)) o b (g (f Y))) 512 →
        Pf Ξ (Link (v.map (g ∘ f)) o (g (f U)) J b) 512 →
        Covers Ξ (v.map (g ∘ f)) (g (f z)) k o → Pf Ξ .bot d) →
      Pf Δ .bot (max d (2^249)+2^245)

def TakeMarks (Γ : List (HF.Formula n)) (w v : Site n) (κ t₀ a Y U : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z h₀, Pf Δ (Force.valid (v.map f) z) 512 → Pf Δ (edge (v.map f) z (f t₀)) (2^245) →
      Pf Δ (Force.valid (w.map f) h₀) 512 → Pf Δ (cutF z (f κ) h₀) 512 →
      Marks Δ (w.map f) (v.map f) z h₀ (f a) (f Y) (f U) → Pf Δ .bot (2^249+2^248)

def Decision (Γ : List (HF.Formula n)) (w v : Site n) (κ q η : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t₀ a i Y U, Pf Δ (Force.valid (v.map f) t₀) 512 →
      Pf Δ (edge (v.map f) t₀ (f q)) 512 → Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Pf Δ (History (v.map f) (f q) i Y U) (2^248+2^247+10214) →
      TakeMarks Δ (w.map f) (v.map f) (f κ) t₀ a Y U →
      Pf Δ .bot (2^250+2^246+2^245)

theorem General.map (u : General Γ w v κ) (i : Force.extend f Γ Δ) :
    General Δ (w.map f) (v.map f) (f κ) :=
  fun j => u (comp i j)
theorem Covers.map (u : Covers Γ v z k a) (i : Force.extend f Γ Δ) :
    Covers Δ (v.map f) (f z) (f k) (f a) :=
  fun j => u (comp i j)
theorem Marks.map (u : Marks Γ w v z h a Y U) (i : Force.extend f Γ Δ) :
    Marks Δ (w.map f) (v.map f) (f z) (f h) (f a) (f Y) (f U) :=
  fun j => u (comp i j)
theorem TakeMarks.map (u : TakeMarks Γ w v κ t a Y U) (i : Force.extend f Γ Δ) :
    TakeMarks Δ (w.map f) (v.map f) (f κ) (f t) (f a) (f Y) (f U) :=
  fun j => u (comp i j)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
