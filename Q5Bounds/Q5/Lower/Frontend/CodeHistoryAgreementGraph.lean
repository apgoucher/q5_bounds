import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPair

/-! # Reading the separated graph of numerical values

The result template takes the output, the index and four parameters.
Its extra slot under Separation is for the ordered pair code itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong
open private Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {g f a b c x y i j U : Fin n}

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (orderedDepth numberDepth entryDepth)
open GraphKit (depth_ex)
variable {w : Fin n} {σ : Fin 4 → Fin n} {P : HF.Formula 6}

def args (σ : Fin 4 → Fin n) (i x : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (Fin.cases i σ)

def result (P : HF.Formula 6) (σ : Fin 4 → Fin n) (i x : Fin n) :=
  rename (args σ i x) P

def select (P : HF.Formula 6) :=
  DecoderLookup.graph (result P (fun j => j.succ.succ.succ) 1 0)

def point (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w i x : Fin n) :=
  andF (ordered i x w) (andF (number i) (result P σ i x))

def hits (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w : Fin n) :=
  ex (ex (point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0))

theorem resMap (ρ : Fin n → Fin m) (σ : Fin 4 → Fin n) (i x : Fin n) :
    rename ρ (result P σ i x) = result P (ρ ∘ σ) (ρ i) (ρ x) := by
  rw [result,Line.rename_comp,result]
  exact congrArg (fun f => rename f P)
    (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem shape (P : HF.Formula 6) (σ : Fin 4 → Fin n) (w : Fin n) :
    test (select P) σ w = hits P σ w := by
  unfold test select DecoderLookup.graph hits point
  rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,resMap]
  rfl

theorem pointSize (sm : depth P ≤ 500) (σ : Fin 4 → Fin n) (w i x : Fin n) :
    depth (point P σ w i x) ≤ 550 := by
  simp only [point,depth_and,orderedDepth,numberDepth,result,depth_rename]
  omega

theorem selectSize (sm : depth P ≤ 500) : depth (select P) ≤ 1000 := by
  have v := pointSize sm (Fin.succ ∘ Fin.succ ∘ Fin.succ) (0 : Fin 5).succ.succ 1 0
  have t := congrArg depth (shape P (n:=5) Fin.succ 0)
  rw [test,depth_rename,hits,depth_ex,depth_ex] at t
  omega

private theorem equalPair (env : AddSeed.Env Γ) (a : Pf Γ (ordered b y w) 24)
    (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (andF (.eq b i) (.eq y x)) 500 := by
  let l := ordered b y w
  let k := ordered i x w
  have t := ((env.push l).push k).graphComponents (x:=b) (y:=y) (w:=w) (u:=i) (v:=x)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v : Pf (k :: l :: Γ) (andF (.eq b i) (.eq y x)) 472 := t.enlarge (by decide) le_rfl
  apply (a.cut ((extra l r).cut v)).enlarge _ (by decide)
  simp only [price,depth,orderedDepth,depth_and,K]
  decide

private theorem actual (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (point P σ w b y) 0) (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (result P σ i x) 8192 := by
  have k := fit ((pointSize sm σ w b y).trans (by decide))
  have eq := equalPair env (a.left k) r
  have t := env.toEqEnv
  have l := eq.left (of_decide_eq_true rfl)
  have h := eq.right (of_decide_eq_true rfl)
  have f : Order.AtRank.Agree K Γ (args σ b y) (args σ i x) 529 := by
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) j
    · exact ⟨pad h (by decide),Order.AtRank.symm (by decide) t h⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) t l⟩
    · have y := pad (e:=529) (Order.AtRank.refl (k:=K) (by decide) t (σ j)) (by decide)
      exact ⟨y,y⟩
  have m := Order.AtRank.congr t P (by unfold K; omega) _ _ f (by decide)
  have v := (a.right k).right (fit (by simp only [depth_and,numberDepth,result,depth_rename]; omega))
  exact pad (ap m v) (by omega)

theorem readPair (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (hits P σ w) 51) (r : Pf Γ (ordered i x w) 24) :
    Pf Γ (result P σ i x) 8288 := by
  let A := point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0
  let Θ := ex A :: Γ.map (rename Fin.succ)
  let Ξ := A :: Θ.map (rename Fin.succ)
  have b : depth A ≤ 550 := pointSize sm _ _ _ _
  have c : depth (result P σ i x) ≤ 500 := by rw [result,depth_rename]; exact sm
  have y : Pf Ξ (rename Fin.succ (rename Fin.succ (result P σ i x))) 8192 := by
    rw [resMap,resMap]
    exact actual ((env.next (ex A)).next A) sm (w:=w.succ.succ) (b:=1) (y:=0)
      (get List.mem_cons_self) (Strong.raise A (Strong.raise (ex A) r))
  have h : Pf Θ (ex A) 0 := get List.mem_cons_self
  have v := h.exE (q:=rename Fin.succ (result P σ i x)) y
    (room (by rw [depth_ex]; omega)) (room (by rw [depth_rename]; omega))
  exact (Deriv.exE (p:=ex A) (q:=result P σ i x) a v
    (room (by rw [depth_ex,depth_ex]; omega)) (room (by omega)))

theorem split (sm : depth P ≤ 500) (a : Pf Γ (law (select P) U g σ) 0) (w : Fin n) :
    Pf Γ ((HF.Formula.mem w g).imp (part (select P) U σ w)) 26 ∧
    Pf Γ ((part (select P) U σ w).imp (.mem w g)) 26 := by
  have b := rowSize (selectSize sm) U.succ g.succ (Fin.succ ∘ σ) 0
  have t := (a.allE w).enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  rw [renameRow] at t
  have r := fit ((rowSize (selectSize sm) U g σ w).trans (by decide))
  exact ⟨t.left r,t.right r⟩

theorem read (env : AddSeed.Env Γ) (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (entry g i x) 0) :
    Pf Γ (result P σ i x) 8336 := by
  let A := andF (ordered i.succ x.succ 0) (.mem 0 g.succ)
  let Θ := A :: Γ.map (rename Fin.succ)
  have b : Pf Θ A 0 := get List.mem_cons_self
  have k := Strong.raise A a
  rw [renameLaw] at k
  have t := (ap (split sm k 0).1 (b.right (of_decide_eq_true rfl))).right
    (fit ((partSize (selectSize sm) _ _ _).trans (by decide)))
  rw [shape] at t
  have y : Pf Θ (rename Fin.succ (result P σ i x)) 8288 := by
    rw [resMap]
    exact readPair (env.next A) sm t (b.left (of_decide_eq_true rfl))
  exact h.exE (q:=result P σ i x) y (of_decide_eq_true rfl) (room (by rw [result,depth_rename]; omega))

theorem pointMap (ρ : Fin n → Fin m) (σ : Fin 4 → Fin n) (w i x : Fin n) :
    rename ρ (point P σ w i x) = point P (ρ ∘ σ) (ρ w) (ρ i) (ρ x) := by
  rw [point,Line.rename_and,Line.rename_and,resMap]
  rfl

theorem writePair (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (result P σ i x) 0)
    (ni : Pf Γ (number i) 512) (r : Pf Γ (ordered i x w) 24) (uw : Pf Γ (.mem w U) 24) :
    Pf Γ (entry g i x) 800 := by
  have v := ni.andI h (fit (by simp only [depth_and,numberDepth,result,depth_rename]; omega))
  have z : Pf Γ (point P σ w i x) 560 :=
    r.andI v (fit ((pointSize sm _ _ _ _).trans (by decide)))
  let A := point P (Fin.succ ∘ Fin.succ ∘ σ) w.succ.succ 1 0
  have b : depth A ≤ 550 := pointSize sm _ _ _ _
  have pair : Pf Γ (test (select P) σ w) 584 := by
    rw [shape]
    apply Deriv.exI (p:=ex A) i _ (fit (by rw [depth_ex,depth_ex]; omega))
    rw [Line.rename_ex]
    apply Deriv.exI x _ (fit (by rw [depth_ex,depth_rename]; omega))
    unfold A
    rw [pointMap,pointMap]
    exact z
  have hit := ap (split sm a w).2
    (uw.andI pair (fit ((partSize (selectSize sm) _ _ _).trans (by decide))))
  exact pad (Deriv.exI (p:=andF (ordered i.succ x.succ 0) (.mem 0 g.succ)) w
    (r.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

def within (U i x : Fin n) :=
  ex (andF (.mem 0 U.succ) (ordered i.succ x.succ 0))

theorem write (sm : depth P ≤ 500)
    (a : Pf Γ (law (select P) U g σ) 0) (h : Pf Γ (result P σ i x) 0)
    (ni : Pf Γ (number i) 512) (b : Pf Γ (within U i x) d) :
    Pf Γ (entry g i x) (max d 800 + 48) := by
  let A := andF (.mem 0 U.succ) (ordered i.succ x.succ 0)
  let Θ := A :: Γ.map (rename Fin.succ)
  have v : Pf Θ A 0 := get List.mem_cons_self
  have k := Strong.raise A a
  have u := Strong.raise A h
  rw [renameLaw] at k
  rw [resMap] at u
  have z := writePair sm k u (Strong.raise A ni) (w:=0)
    (v.right (of_decide_eq_true rfl)) (v.left (of_decide_eq_true rfl))
  exact b.exE (q:=entry g i x) z (of_decide_eq_true rfl) (of_decide_eq_true rfl)

def pairClosure (U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (.all (.imp (.mem 0 U.succ.succ) (within U.succ.succ 1 0))))

theorem close (r : Pf Γ (rename (fun _ => U) Line.closedF) 96)
    (ni : Pf Γ (number i) 512) (ux : Pf Γ (.mem x U) 128) :
    Pf Γ (within U i x) 520 := by
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have l : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 144 :=
    f.left (fit (by omega))
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have u : Pf Γ ((number i).imp (.mem i U)) 146 :=
    (l.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have h : Pf Γ ((HF.Formula.mem i U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ i.succ 0)))) 146 :=
    (p.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U i x)) 516 :=
    ((ap h (ap u ni)).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k ux) (by decide)

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
