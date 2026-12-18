import Q5Bounds.Q5.Lower.Frontend.CodePermutationName

/-! # Transporting a literal entry of a forcing name along its graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G F M x y z v w u a b p q t c : Fin n}
    {P Q R : HF.Formula n}

/-- A decoded pair or singleton cannot satisfy the fallback clause. -/
theorem mustMatch (h : Pf Γ (orF P (andF Q (N R))) d) (a : Pf Γ R e)
    (sp : depth P ≤ 1000) (sq : depth Q ≤ 1000) (sr : depth R ≤ 1000) :
    Pf Γ P (max d e + 40) := by
  have neg : Pf (N P :: Γ) (N P) 0 := get List.mem_cons_self
  have r : Pf (N P :: Γ) (andF Q (N R)) (max d 0+1) := ap (extra _ h) neg
  have k := r.right (by simp only [N,price,depth_and,depth,K]; omega)
  apply (ap k (extra _ a)).impI.classical.enlarge _ (by omega)
  simp only [price,depth,K]; omega

def links (G F y x c a b : Fin n) :=
  andF (entry y a b) (andF (entry G x a) (label F c b))

def outputs (G F y x c : Fin n) :=
  ex (ex (links G.succ.succ F.succ.succ y.succ.succ x.succ.succ c.succ.succ 1 0))

theorem linksDepth (G F y x c a b : Fin n) : depth (links G F y x c a b) ≤ 128 := by
  simp only [links,depth_and,entryDepth,labelDepth]; decide

theorem outDepth (G F y x c : Fin n) : depth (outputs G F y x c) ≤ 140 := by
  have t := linksDepth G.succ.succ F.succ.succ y.succ.succ x.succ.succ c.succ.succ 1 0
  rw [outputs,depth_ex,depth_ex]; omega

theorem fromMatch {i j : Fin n} (E : EqEnv Γ)
    (k : Pf Γ (nameMatch G F v w i j a b) 0) (o : Pf Γ (ordered x c v) 24)
    (r : Pf Γ (.mem w y) 24) : Pf Γ (outputs G F y x c) 13000 := by
  have h := Hit.mk k ((depNameMatch ..).le.trans (by decide))
  obtain ⟨u,l⟩ := pairInj E h.left.pf o
  have g := entryChange E u (T:=G) (y:=a) (pad h.right.right.left.pf (by decide))
  have t : Pf Γ (label F c b) (max (max 24 24+512) 72+12200) :=
    changeFirst E (label (1 : Fin 3) 0 2) (by rw [labelDepth]; decide) (two F b)
      l h.right.right.right.pf
  have m : Pf Γ (entry y a b) 84 := by
    apply Deriv.exI w _ (of_decide_eq_true rfl)
    exact h.right.left.pf.andI r (of_decide_eq_true rfl)
  have h' : Goal Γ (outputs G F y x c) 13000 := by
    unfold outputs
    refine Goal.raise (d:=12800+12+12) ?_ (by decide)
    apply Goal.witness a
    rw [Line.rename_ex]
    apply Goal.witness b
    exact ((done m).leftRight ((done g).leftRight (done t))).raise (by decide)
  exact h' ((outDepth ..).trans (by decide))

private theorem fromMember (E : EqEnv Γ)
    (k : Pf Γ (member .name G F v w) 24) (o : Pf Γ (ordered x c v) 24)
    (r : Pf Γ (.mem w y) 24) : Pf Γ (outputs G F y x c) 13192 := by
  have j : Goal Γ (ex (ex (ordered 1 0 v.succ.succ))) 48 := by
    apply Goal.witness x
    rw [Line.rename_ex]
    apply Goal.witness c
    exact done o
  let A := nameMatch (up4 G) (up4 F) (up4 v) (up4 w) 3 2 1 0
  have l := mustMatch (P:=ex (ex (ex (ex A)))) (Q:=.eq v w) k
    (j (of_decide_eq_true rfl)) (by unfold A; simp only [depth_ex,depNameMatch]; decide)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openFour l (by unfold A; rw [depNameMatch]; decide) ((outDepth ..).trans (by decide))
    (e:=13000) ?_
  intro Θ i h
  exact fromMatch (G:=up4 G) (F:=up4 F) (x:=up4 x) (c:=up4 c) (v:=up4 v)
    (w:=up4 w) (i:=3) (j:=2) (a:=1) (b:=0) (y:=up4 y)
    (E.map i) h (carry i o) (carry i r)

/-- One opening gives the transported child and its own label together. -/
theorem atRow (E : EqEnv Γ) (h : Pf Γ (graph .name G M F) 0)
    (g : Pf Γ (entry G y z) 512) (r : Pf Γ (entry y x c) 512) :
    Pf Γ (outputs G F z x c) 14000 := by
  have cv := readCovers E h g
  refine pad (openAt (Q:=outputs G F z x c) r (of_decide_eq_true rfl)
    ((outDepth ..).trans (by decide)) (e:=13323) ?_) (by decide)
  intro Θ i k
  have l := Hit.mk k (of_decide_eq_true rfl)
  have z' := carry i cv
  rw [renCovers] at z'
  have v := forward (v:=0) z' (pad l.right.pf (by decide))
  refine openAt v ?_ (by rw [depth_rename]; exact (outDepth ..).trans (by decide)) (e:=13192) ?_
  · have := depMember Target.name G.succ.succ F.succ.succ (Fin.succ 0) 0
    rw [depth_and,depth]; omega
  intro Λ j u
  have s := depMember Target.name G.succ.succ F.succ.succ (Fin.succ 0) 0
  have t := Hit.mk u (by rw [depth_and,depth]; omega)
  exact fromMember (G:=G.succ.succ) (F:=F.succ.succ) (v:=1) (w:=0)
    (x:=x.succ.succ) (c:=c.succ.succ) (y:=z.succ.succ)
    (E.map (comp i j)) t.right.pf (carry j l.left.pf) t.left.pf

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
