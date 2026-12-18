import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrice

/-! # Extracting simultaneous forced facts without a generic filter -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p z : Fin n}

abbrev descent := 2^250

/-- To rule out a pair of forced facts it suffices to refute them at
one common condition. The first fact descends to the second condition. -/
theorem refutePair {a b : HF.Formula r} {σ : Fin r → Fin n}
    (laws : Laws Γ w) (ha : depth a ≤ 2^246) (hb : depth b ≤ 2^246)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ q, Pf Δ (valid (w.map f) q) T →
      Pf Δ (tr (w.map f) q (f ∘ σ) a) descent →
      Pf Δ (tr (w.map f) q (f ∘ σ) b) T → Pf Δ .bot d) :
    Pf Γ (tr w p σ (a.imp (N b))) (d+20) := by
  let Γ' := below Γ w p σ a
  let w' := w.map Fin.succ
  let τ := Fin.succ ∘ σ
  have ι := intoBelow Γ w p σ a
  have j := intoBelow Γ' w' 0 τ b
  have v := topValid Γ' w' 0 τ b
  have old := carryValid j (topValid Γ w p σ a)
  have e := topEdge Γ' w' 0 τ b
  have h := Force.down (Force.Laws.map laws (Force.comp ι j)) (ha.trans (by decide)) old v
    (pad e (by omega)) (carryTr j (topForced Γ w p σ a))
  have hit := body (Force.comp ι j) 0 v (pad h (by unfold descent T; omega)) (topForced Γ' w' 0 τ b)
  have neg := impI (Γ:=Γ') (a:=b) (b:=.bot) (σ:=τ) (w:=w') (p:=0)
    (by rw [depth,depth]; unfold B; omega) hit
  exact impI (a:=a) (b:=N b) (by simp only [depth]; unfold B; omega) neg

def book := rename row (premise Line.acceptable)
def answer := rename row readout
def conflict := book.imp (N answer)
def noneAtRoot : HF.Formula 1 := .all (.all (.all (.all (.all (.all conflict)))))
def success := N noneAtRoot

theorem bookDepth : depth book ≤ 2^246 := by
  have h := Line.Ground.depth_line Line.acceptable_depth245
  rw [Line.Ground.lineF,depth_rename,depth] at h
  rw [book,depth_rename]
  omega

theorem answerDepth : depth answer ≤ 2^246 := by
  have h := Line.Ground.depth_line Line.acceptable_depth245
  rw [Line.Ground.lineF,depth_rename,depth] at h
  have u := Line.ScreenDepth.search_depth MatrixEval.check
  have a := Search.positiveCost
  rw [answer,depth_rename,readout,depth,Line.Ground.positive,depth_rename]
  omega

private theorem quantifiedDepth {a b : HF.Formula 7}
    (ha : depth a ≤ 2^246) (hb : depth b ≤ 2^246) :
    depth (N (HF.Formula.all (.all (.all (.all (.all (.all (a.imp (N b))))))))) ≤ B := by
  simp only [depth]
  unfold B
  omega

theorem successDepth : depth success ≤ B :=
  quantifiedDepth bookDepth answerDepth

/-- The checked name always occupies the last free slot as the name
binders are introduced. The original input is a ground parameter. -/
structure Denial (Γ : List (HF.Formula n)) (w : Site n) (z : Fin n)
    (σ : Fin (r+1) → Fin n) : Prop where
  laws : Laws Γ w
  site : Pf Γ (siteAt w) T
  input : Pf Γ (inputAt (σ (Fin.last r)) z) T
  live : ∀ i, Pf Γ (named w (σ i)) T
  deny : Pf Γ (N (goal z)) T

variable {σ : Fin (r+1) → Fin n}

theorem Denial.map {f : Fin n → Fin m} (h : Denial Γ w z σ) (ι : Force.extend f Γ Δ) :
    Denial Δ (w.map f) (f z) (f ∘ σ) := by
  refine ⟨Force.Laws.map h.laws ι,?_,?_,fun i => carry ι (h.live i),?_⟩
  · have a := carry ι h.site
    rw [siteAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · have a := carry ι h.input
    rw [inputAt,Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · have a := carry ι h.deny
    rw [N,rename,goal,Line.rename_comp] at a
    exact a

theorem Denial.bind (h : Denial Γ w z σ) :
    Denial (binder Γ w) (w.map Fin.succ) z.succ (Fin.cases 0 (Fin.succ ∘ σ)) := by
  have b := h.map (intoBinder Γ w)
  refine ⟨b.laws,b.site,b.input,?_,b.deny⟩
  intro i
  exact Fin.cases (topName Γ w) b.live i

private def Avoid (u : HF.Formula (r+1)) (d : Nat) :=
  depth u ≤ B → ∀ {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {z : Fin n} {σ : Fin (r+1) → Fin n}, Denial Γ w z σ → ∀ p, Pf Γ (tr w p σ u) d

private theorem more {u : HF.Formula (r+2)} (h : Avoid u d) : Avoid (.all u) (d+6) := by
  intro small n Γ w z σ b p
  rw [depth] at small
  exact allI (by rw [depth]; omega) (h (by omega) b.bind _)

private theorem finishDeny {σ : Fin 7 → Fin n} (h : Denial Γ w z σ)
    (v : Pf Γ (valid w p) T) (a : Pf Γ (tr w p σ book) descent)
    (b : Pf Γ (tr w p σ answer) T) : Pf Γ .bot (descent+301) := by
  rw [book,tr,Line.Ground.translateRename] at a
  rw [answer,tr,Line.Ground.translateRename] at b
  have le : T ≤ descent := by decide
  have g := pack (σ:=σ) (w:=w) (z:=z) (p:=p) (pad h.site le) (pad h.input le)
    (pad v le) (fun i => pad (h.live i) le) a (pad b le)
  exact pad (ap h.deny g) (by omega)

private theorem avoidRow : Avoid conflict (descent+321) := by
  intro _ n Γ w z σ h p
  exact refutePair (p:=p) (d:=descent+301) (σ:=σ) h.laws bookDepth answerDepth
    (fun ι _ v a b => finishDeny (h.map ι) v a b)

theorem deny {σ : Fin 1 → Fin n} (h : Denial Γ w z σ) (p : Fin n) :
    Pf Γ (tr w p σ noneAtRoot) (descent+357) := by
  have sm := successDepth
  rw [success,N,depth] at sm
  have t : Avoid noneAtRoot (descent+357) :=
    more (more (more (more (more (more avoidRow)))))
  exact t (by omega) h p

end Q5Bounds.Frontend.SetProof.Prepared
end
