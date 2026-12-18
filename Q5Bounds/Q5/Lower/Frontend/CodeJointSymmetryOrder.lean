import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryAction
import Q5Bounds.Q5.Lower.Frontend.CodeJointArithmetic

/-! # Reducing the order argument to two graphs at each refinement

Choose the refinement before the graphs. The five parameters are
fixed by the name graph, while the original condition need only
move to a condition compatible with that particular refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {Ω : List (HF.Formula 1)}

/-- The image Separation law can be added once to the input. -/
def context (Ω : List (HF.Formula 1)) := closedAtInput law :: Ω

abbrev inputs (Ω : List (HF.Formula 1)) := Joint.augment (context Ω)

theorem retained (Ω : List (HF.Formula 1)) :
    Order.closed 12 law ∈ site (full (inputs Ω)) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))

def Compatible (Γ : List (HF.Formula n)) (w : Site n) (M p q : Fin n)
    (σ : Fin r → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f q)) 512 →
    (∀ {k} {Θ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Θ →
      ∀ F H p' z, Action Θ (w.map (g ∘ f)) (g (f M)) F H →
      Swap Θ (g (f M)) F (g (f p)) p' →
      (∀ i, Swap Θ (g (f M)) H (g (f (σ i))) (g (f (σ i)))) →
      Pf Θ (Force.valid (w.map (g ∘ f)) p') 512 →
      Pf Θ (Force.valid (w.map (g ∘ f)) z) 512 →
      Pf Θ (edge (w.map (g ∘ f)) z p') 512 →
      Pf Θ (edge (w.map (g ∘ f)) z (g t)) 512 →
      Pf Θ .bot (36*T+20000)) →
    Pf Δ .bot (37*T)

theorem dense (s : Setup Γ w B M) (a : Compatible Γ w M p q σ)
    (vp : Pf Γ (Force.valid w p) 512) (v : ∀ i, Pf Γ (named w (σ i)) 512) :
    Dense Γ w p q σ := by
  intro m Δ f i t vt tq go
  apply a i t vt tq
  intro k Θ g j F H p' z action cp fixNames valid vz zp zt
  have e := comp i j
  have live := fun l => Foundation.carryName e (v l)
  exact go j p' z valid vz zp zt incidence
    ⟨_,_,_,_,s.map e,action,cp,fixNames,carryValid e vp,valid,live,live⟩

/-- The remaining local construction at the term order. Its statement
mentions neither the translation of the tested predicate nor the
equality and membership proofs. -/
def Construction (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full (inputs Ω))) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 →
    ∀ c L q r, Head.Level Δ b M c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (progressSite.map f) q) 512 →
      Pf Δ (Force.valid (progressSite.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (progressSite.map f) q r) (2^239) →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (progressSite.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) (2^120)) →
          Compatible Δ (progressSite.map f) M q r τ

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem orders (t : Construction Ω) : Joint.Orders (inputs Ω) := by
  intro m Δ f i W κ U b M a o co k Θ g j c L q r l cut v vr small qr τ live low
  have e := comp i j
  have lws := (setupLaws (withCollection (base (full (inputs Ω))))).map e
  have ns := (setupNumbers (checks (full (inputs Ω)))).map e
  have u : Setup Θ (progressSite.map (g ∘ f)) (g b) (g M) :=
    ⟨(a.map j).high,lws.pair,NumberCases.obtainZero lws.nums.seed,
      DecoderArithmetic.Values.closedMap e (retained Ω),ns.data,ns.closed⟩
  have co' := carry j co
  rw [Head.cofinal,Line.rename_comp] at co'
  have act : Compatible Θ (progressSite.map (g ∘ f)) (g M) q r τ :=
    t e (g W) (g κ) (g U) (g b) (g M) (a.map j) (o.map j) co' c L q r l cut v vr small qr τ live low
  intro l Λ h y
  exact dense u act v live y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
