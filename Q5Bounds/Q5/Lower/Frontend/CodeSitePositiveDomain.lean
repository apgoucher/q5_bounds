import Q5Bounds.Q5.Lower.Frontend.CodeRowTermZero
import Q5Bounds.Q5.Lower.Frontend.CodeRowInputBook

/-! # Moving the inductive set in the book through the domain guard

Every element of the selected omega belongs to the region. The witnesses
for zero and successor therefore remain usable when all quantifiers in
inductiveness are restricted to that region.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad get carry extra ap fit)
open HistoryAgreement.Graph (Ground)
open private LaverWA0.VonNeumannArithmetic.inductiveSet
  from Q5Bounds.Theory.VonNeumannArithmetic
open private Line.rename_number Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {U w x : Fin n}

def inside (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) p)

def someIn (U : Fin n) (p : HF.Formula (n+1)) : HF.Formula n :=
  (inside U (p.imp .bot)).imp .bot

abbrev entryDomain (w : Fin n) := Row.Input.domain w

private theorem element (G : Ground Γ U) (dom : Pf Γ (entryDomain w) 24)
    (mem : Pf Γ (.mem x w) 24) : Pf Γ (.mem x U) 513 := by
  have h : Pf Γ (Superhuge.both (.mem x w) (number x)) 26 :=
    (dom.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact Row.Rejection.Term.inRegion G (pad (ap (h.left (of_decide_eq_true rfl)) mem) (by decide))

private theorem guarded {p : HF.Formula (n+1)} (U : Fin n)
    (sm : depth p ≤ 500) (h : Pf Γ (.all p) 24) : Pf Γ (inside U p) 40 := by
  have y : Pf (Γ.map (rename Fin.succ)) p 26 :=
    h.fresh.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  apply (extra (.mem 0 U.succ) y).impI.allI.enlarge _ (by decide)
  simp only [price,depth,Strong.K]
  omega

private theorem someStep {v : HF.Formula (n+2)} (G : Ground Γ U)
    (dom : Pf Γ (entryDomain w) 24) (small : depth v ≤ 500)
    (premise : Pf Γ (ex (andF (.all v) (.mem 0 w.succ))) 60) :
    Pf Γ (someIn U (andF (inside U.succ v) (.mem 0 w.succ))) 800 := by
  let P := andF (.all v) (.mem 0 w.succ)
  let Q := andF (inside U.succ v) (.mem 0 w.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have a : Pf Δ P 0 := get List.mem_cons_self
  have rp : price P ≤ Strong.K := by
    simp only [P,price,depth_and,depth,Strong.K]
    omega
  have rq : price Q ≤ Strong.K := by
    simp only [Q,inside,price,depth_and,depth,Strong.K]
    omega
  have dom' : Pf Δ (entryDomain w.succ) 24 := Strong.raise P dom
  have l := element (G.map (Strong.bind Γ P)) dom' (a.right rp)
  have b : Pf Δ Q 64 := (guarded U.succ small (a.left rp)).andI (a.right rp) rq
  let R := inside U (Q.imp .bot)
  have u : Pf (rename Fin.succ R :: Δ) ((HF.Formula.mem 0 U.succ).imp (Q.imp .bot)) 2 := by
    have t : Pf [R] R 0 := get List.mem_cons_self
    apply (t.fresh.enlarge (max_le le_rfl (show price R ≤ Strong.K by
      simp only [R,Q,inside,price,depth_and,depth,Strong.K]
      omega)) le_rfl).weaken
    intro q h
    obtain rfl := List.mem_singleton.mp h
    exact List.mem_cons_self
  have y : Pf Δ (rename Fin.succ (R.imp .bot)) 518 := by
    apply (ap (ap u (extra _ l)) (extra _ b)).impI.enlarge _ (by decide)
    simp only [R,price,Strong.K,depth,depth_rename,Q,inside,depth_and]
    omega
  apply pad (premise.exE (q:=R.imp .bot) (p:=P) y ?_ ?_) (by decide)
  · simp only [price,Strong.K,P,depth_ex,depth_and,depth]
    omega
  · simp only [price,Strong.K,R,Q,inside,depth_and,depth]
    omega

def firstIn (U w : Fin n) := someIn U (andF (inside U.succ
  ((HF.Formula.mem 0 (1 : Fin (n+2))).imp .bot)) (.mem 0 w.succ))

def stepIn (U w x : Fin n) := someIn U (andF (inside U.succ
  (Superhuge.both (.mem 0 1) (orF (.mem 0 x.succ.succ) (.eq 0 x.succ.succ)))) (.mem 0 w.succ))

def inductIn (U w : Fin n) := andF (firstIn U w)
  (inside U ((HF.Formula.mem 0 w.succ).imp (stepIn U.succ w.succ 0)))

theorem insideOmega (G : Ground Γ U) (ind : Pf Γ (LaverWA0.VonNeumannArithmetic.inductiveSet w) 24)
    (dom : Pf Γ (entryDomain w) 24) : Pf Γ (inductIn U w) 1024 := by
  have h := ind.left (of_decide_eq_true rfl)
  have fst : Pf Γ (firstIn U w) 800 :=
    someStep G dom (of_decide_eq_true rfl) (pad h (by decide))
  have s := ind.right (of_decide_eq_true rfl)
  let M := HF.Formula.mem 0 w.succ
  let N := HF.Formula.mem 0 U.succ
  let Δ := M :: N :: Γ.map (rename Fin.succ)
  have a := Force.comp (Strong.bind Γ N) (Force.addContext _ M)
  have D : Pf Δ (entryDomain w.succ) 24 := carry a dom
  have q : Pf Δ (ex (andF (successor 1 0) (.mem 0 w.succ.succ))) 60 :=
    pad (ap (extra M (extra N (s.fresh.enlarge (show _ ≤ Strong.K from of_decide_eq_true rfl) le_rfl)))
      (get (d:=0) List.mem_cons_self)) (by decide)
  have t : Pf Δ (stepIn U.succ w.succ 0) 800 :=
    someStep (G.map a) D (of_decide_eq_true rfl) q
  have next : Pf Γ (inside U (M.imp (stepIn U.succ w.succ 0))) 810 :=
    t.impI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (fst.andI next (of_decide_eq_true rfl)) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
