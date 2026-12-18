import Q5Bounds.Q5.Lower.Frontend.CodeComposeSyntax

/-! # Inputs retained under the open comparison arguments -/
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

/-- The auxiliary calculations use ordinary equality, intersection,
and the conclusion of induction on the level computation predicate. -/
structure Ground (Γ : List (HF.Formula n)) : Prop where
  equality : EqEnv Γ
  meet : closed n intersection ∈ Γ
  levels : Pf Γ (.all (levelAt 0)) (2^100)

theorem Ground.map (h : Ground Γ) (j : Force.extend σ Γ Δ) : Ground Δ := by
  have k := Force.carry j h.levels
  rw [rename,renLevelAt] at k
  exact ⟨h.equality.map j,j _ h.meet,k⟩

theorem Ground.push (h : Ground Γ) (p : HF.Formula n) : Ground (p :: Γ) :=
  ⟨h.equality.push _,.tail _ h.meet,extra _ h.levels⟩

theorem Ground.fresh (h : Ground Γ) : Ground (Γ.map (rename Fin.succ)) :=
  h.map (σ:=Fin.succ) (fun _ j => List.mem_map_of_mem j)

theorem Ground.next (h : Ground Γ) (P : HF.Formula (n+1)) :
    Ground (P :: Γ.map (rename Fin.succ)) := h.map (added P Γ)

theorem up (Γ : List (HF.Formula n)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ i => List.mem_map_of_mem i

/-- The two calculations used at a coordinate in the induction step. -/
structure Restriction : Prop where
  cut : ∀ {n} {Γ : List (HF.Formula n)} {x s t : Fin n}, Ground Γ →
    Pf Γ (inLevelF x s) 24 → Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
    (y : Fin n) → Pf Γ (ex (cutF y.succ t.succ 0)) (2^144)
  lower : ∀ {n} {Γ : List (HF.Formula n)} {g x y s t a b : Fin n}, Ground Γ →
    Pf Γ (regularF s) 0 → Pf Γ (stepF g s x y) 0 → Pf Γ (stepF g s y y) 0 →
    Pf Γ (.mem t s) 0 → Pf Γ (coordinateF t) 0 →
    Pf Γ (cutF x t a) 24 → Pf Γ (cutF y t b) 0 →
    Pf Γ (stepF g t a b) (2^180)

structure Data (Γ : List (HF.Formula n)) (g s x y : Fin n) : Prop extends Ground Γ where
  hyp : Pf Γ (prior s g) 0
  reg : Pf Γ (regularF s) 0
  hist : Pf Γ (history g s) 0
  xy : Pf Γ (stepF g s x y) 0
  yy : Pf Γ (stepF g s y y) 0

theorem Data.map (h : Data Γ g s x y) (j : Force.extend σ Γ Δ) :
    Data Δ (σ g) (σ s) (σ x) (σ y) := by
  have a := Force.carry j h.hyp
  have b := Force.carry j h.reg
  have c := Force.carry j h.hist
  have d := Force.carry j h.xy
  have e := Force.carry j h.yy
  rw [renPrior] at a
  rw [renReg] at b
  rw [renameHistory] at c
  rw [renameStep] at d e
  exact ⟨h.toGround.map j,a,b,c,d,e⟩

structure At (Γ : List (HF.Formula n)) (g s x y t : Fin n) : Prop extends Data Γ g s x y where
  earlier : Pf Γ (.mem t s) 0
  coord : Pf Γ (coordinateF t) 0

theorem At.map (h : At Γ g s x y t) (j : Force.extend σ Γ Δ) :
    At Δ (σ g) (σ s) (σ x) (σ y) (σ t) := by
  have a := Force.carry j h.coord
  rw [renCoord] at a
  exact ⟨h.toData.map j,Force.carry j h.earlier,a⟩

theorem At.next (h : At Γ g s x y t) (P : HF.Formula (n+1)) :
    At (P :: Γ.map (rename Fin.succ)) g.succ s.succ x.succ y.succ t.succ :=
  h.map (added P Γ)

theorem At.regular (h : At Γ g s x y t) : Pf Γ (regularF t) 24 := by
  have k := Hit.mk h.coord (small (dep_coord t))
  rw [GraphKit.Orders.coordinateF,Line.rename_and] at k
  exact k.left.pf

open private Change.transitiveAt from Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction

theorem At.lowerHistory (h : At Γ g s x y t) : Pf Γ (history g t) 61 := by
  have b : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h.hist,small (histDepth g s)⟩
  have a : Pf Γ (.all (.imp (.mem 0 t.succ) (.mem 0 s.succ))) 51 :=
    ap (((Change.transitiveAt h.reg).allE t).enlarge (of_decide_eq_true rfl) le_rfl) h.earlier
  let p := HF.Formula.mem 0 t.succ
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have k := ap (extra p (a.fresh.enlarge (of_decide_eq_true rfl) le_rfl)) i
  have r := (b.fresh.under p).ap k
  exact ((done r.pf).imp.all (small (histDepth g t)))

theorem At.row (h : At Γ g s x y t) (r a : Fin n) :
    Hit Γ (equation g t r a) 7 := by
  have b : Hit Γ (.all (.imp (.mem 0 s.succ) (rows g.succ 0))) 0 :=
    ⟨h.hist,small (histDepth g s)⟩
  have c := b.atSlot t
  rw [rename,renRows] at c
  have u : Hit Γ (rows g t) 3 := c.ap h.earlier
  have v := u.atSlot r
  rw [rename,renEquation] at v
  have w := v.atSlot a
  rw [renEquation] at w
  exact w

theorem At.chainAt (h : At Γ g s x y t) (r a b : Fin n) :
    Hit Γ (chain g t r a b) 68 := by
  have u := (Hit.mk h.hyp (small (depthPrior s g))).atSlot t
  rw [rename,renStage] at u
  have v : Hit Γ (atStage t g) 3 := u.ap h.earlier
  have e := (v.ap h.regular).ap h.lowerHistory
  have c := e.atSlot r
  rw [rename,rename,renChain] at c
  have d := c.atSlot a
  rw [rename,renChain] at d
  have f := d.atSlot b
  rw [renChain] at f
  exact f

end Q5Bounds.Frontend.SetProof.Order.Compose
end
