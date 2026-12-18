import Q5Bounds.Q5.Lower.Frontend.CodeHeadCheck
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstDense
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC

/-! # Dependent choice at one head and its witnessed solution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

/-- The witness and its law arrive together at one refinement. -/
theorem openEx {a : HF.Formula (k+1)}
    (o : Force.Preorder Γ w) (hp : Pf Γ (Force.valid w p) 512)
    (sz : depth (ex a) ≤ 140) (yes : Pf Γ (F p w.carrier w.order σ (ex a)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (F q (f w.carrier) (f w.order) (Fin.cases y (f ∘ σ)) a) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 19) := by
  have denied : Pf Γ (F p w.carrier w.order σ (.all (.imp a .bot))) (e+10+4) := by
    apply introEvery (by simp only [depth_ex,depth] at sz ⊢; omega)
    intro m Δ f i y
    apply introAt _ (by simp only [depth_ex,depth] at sz ⊢; omega)
    intro b Ξ g j q vq qp ay
    have eq : g ∘ (Fin.cases y (f ∘ σ)) = Fin.cases (g y) ((g ∘ f) ∘ σ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [eq] at ay
    exact go (comp i j) q (g y) vq qp ay
  change Pf Γ (F p w.carrier w.order σ (.imp (.all (.imp a .bot)) .bot)) d at yes
  change depth (.imp (.all (.imp a .bot)) .bot) ≤ 140 at sz
  exact pad (applyAt sz yes hp (ap (o.refl p) hp) denied) (by omega)

def runLaw : HF.Formula 4 :=
  let ext : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  andF (seqFormula 0 3 2) (.all (.imp (.mem 0 4) (ex (ex
    (andF (seqFormula 1 2 5) (andF ext (andF (entry 3 2 0) (entry 4 1 0))))))))

def Run (w : Site n) (q κ X R u : Fin n) :=
  F q w.carrier w.order (Fin.cases u (three R X κ)) runLaw

theorem applyDC (o : Force.Preorder Γ w) (hq : Pf Γ (Force.valid w q) 512)
    (dc : Pf Γ (dcAt w.carrier w.order q x) d)
    (ax : Pf Γ (F q w.carrier w.order (three z y x) nonemptyF) e)
    (ar : Pf Γ (F q w.carrier w.order (three z y x) Q5Bounds.Choice.total) l) :
    Pf Γ (F q w.carrier w.order (three z y x) solution)
      (max (max d (2^239)) (max e l)+14) := by
  have t := everyAt (by decide +kernel) (show Pf Γ (F q w.carrier w.order
    (fun _ => x) dcFormula) (d) from dc) y
  have left : Pf Γ (F q w.carrier w.order (three z y x) instanceF) (d+4) := by
    have e : Fin.cases z (Fin.cases y (fun _ : Fin 1 => x)) = three z y x :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have t' := everyAt (by decide +kernel) t z
    rw [e] at t'
    exact t'

  unfold instanceF at left
  have qq := ap (o.refl q) hq
  have a := applyAt (by decide +kernel) left hq qq ax
  exact pad (applyAt (by decide +kernel) a hq qq ar) (by omega)

theorem withRun (o : Force.Preorder Γ w) (hp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (dcAt w.carrier w.order p κ) d)
    (x : Pf Γ (F p w.carrier w.order (three R X κ) nonemptyF) e)
    (r : Pf Γ (F p w.carrier w.order (three R X κ) Q5Bounds.Choice.total) l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Pf Δ (Run (w.map f) q (f κ) (f X) (f R) y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d (2^239)) (max (max e l) l') + 33) := by
  refine pad (openEx (a:=runLaw) (e:=l') (σ:=three R X κ) o hp (by decide +kernel)
    (applyDC o hp dc x r) ?_) (by omega)
  intro m Δ f i q y vq qp law
  rw [SetArithmetic.three_map] at law
  exact go i q y vq qp law

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
