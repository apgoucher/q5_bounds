import Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger

/-! # Ordinary induction at the fixed history -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF rawF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {g s t r a b c : Fin n} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m}

def ready (g : Fin n) :=
  HF.Formula.all (.imp (prior 0 g.succ) (atStage 0 g.succ))

private theorem localChain (k : Ground Γ) (l : Restriction)
    (ih : Pf Γ (prior s g) 0) (reg : Pf Γ (regularF s) 0)
    (hist : Pf Γ (history g s) 0) (x y z : Fin n) :
    Goal Γ (chain g s x y z) (2^180+604) := by
  let a := stepF g s x y
  let b := stepF g s y y
  let c := stepF g s y z
  let Δ := c :: b :: a :: Γ
  have h : Data Δ g s x y :=
    ⟨((k.push a).push b).push c,extra c (extra b (extra a ih)),
      extra c (extra b (extra a reg)),extra c (extra b (extra a hist)),
      get (.tail _ (.tail _ List.mem_cons_self)),get (.tail _ List.mem_cons_self)⟩
  have r := h.result l (z:=z) (get List.mem_cons_self)
  exact (done r).imp.imp.imp

private theorem localStage (k : Ground Γ) (l : Restriction)
    (ih : Pf Γ (prior s g) 0) :
    Goal Γ (atStage s g) (2^180+620) := by
  let a := regularF s
  let b := history g s
  let Ξ := b :: a :: Γ
  have i : Pf Ξ a 0 := get (.tail _ List.mem_cons_self)
  have j : Pf Ξ b 0 := get List.mem_cons_self
  have f := Force.comp (Force.comp (up Ξ) (up _)) (up _)
  have p := Force.carry f (extra b (extra a ih))
  have q := Force.carry f i
  have r := Force.carry f j
  rw [renPrior] at p
  unfold a at q
  unfold b at r
  rw [renReg] at q
  rw [renameHistory] at r
  exact (localChain (((k.push a).push b).map f) l p q r 2 1 0).all.all.all.imp.imp

theorem progress (k : Ground Γ) (l : Restriction) (g : Fin n) :
    Pf Γ (ready g) (2^180+626) := by
  have a := localStage (k.next (prior 0 g.succ)) l (g:=g.succ) (s:=0) (get List.mem_cons_self)
  have u := stageDepth 0 g.succ
  have v := depthPrior 0 g.succ
  exact a.imp.all (by simp only [depth]; omega)

theorem through (k : Ground Γ) (l : Restriction)
    (h : closed n (close (inductionF C)) ∈ Γ) (g s : Fin n) :
    Hit Γ (atStage s g) (2^180+629) := by
  have b : depth (inductionF C) + 1 ≤ 2^252 + 32 := by
    rw [depth_induction]
    have a := Cdepth
    omega
  have t := reopenAt (p:=inductionF C) (fun _ => g) b h
  simp only [inductionF,progressiveF,beforeF,C,rename,renStage] at t
  have u : Pf Γ ((ready g).imp (.all (atStage 0 g.succ))) 2 := t
  have z := ap u (progress k l g)
  have d := stageDepth 0 g.succ
  have f := (Hit.mk z (by rw [depth]; omega)).atSlot s
  rw [renStage] at f
  exact f

private theorem target (k : Hit Γ (atStage s g) (2^180+629)) (x y z : Fin n) :
    Pf Γ ((regularF s).imp ((history g s).imp (chain g s x y z))) (2^225) := by
  let a := regularF s
  let b := history g s
  let Ξ := b :: a :: Γ
  have i : Pf Ξ a 0 := get (.tail _ List.mem_cons_self)
  have j : Pf Ξ b 0 := get List.mem_cons_self
  have u := ((((k.under a).under b).ap i).ap j).atSlot x
  rw [rename,rename,renChain] at u
  have v := u.atSlot y
  rw [rename,renChain] at v
  have w := v.atSlot z
  rw [renChain] at w
  have r := regDepth s
  have h := histDepth g s
  have i : Pf Ξ (chain g s x y z) (2^180+637) := w.pf
  have v := chainDepth g s x y z
  exact pad ((done i).imp.imp (by unfold a b; simp only [depth]; omega)) (by decide)

theorem deriveFrom (h : Inputs Ω) (l : Restriction)
    (q : Pf (base 5 Ω) (.all (levelAt 0)) (2^100)) :
    StepComposition Ω :=
  target (through ⟨h.equality.atBase 5,source h.meet,q⟩ l (source h.steps) 1 0) 2 3 4

end Q5Bounds.Frontend.SetProof.Order.Compose
end
