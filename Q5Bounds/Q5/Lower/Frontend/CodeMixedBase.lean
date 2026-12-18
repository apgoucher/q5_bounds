import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeTable
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition

/-! # At a fixed index the two firings have a common destination

At a used index every image row belongs to the cut. A firing of this
row can be sent on to the refinement with its original antecedent.
At the other indices the refinement has no row at all. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

theorem usedDepth (p t τ i : Fin n) : depth (used p t τ i) = 45 := by
  simp only [used,depth_ex,Switch.orDepth,Table.depHas]; rfl

theorem seen (a : Pf Γ (orF (hasF p τ i y x) (hasF t τ i y x)) d) :
    Pf Γ (used p t τ i) (d+24) := by
  unfold used
  apply Deriv.exI y (d:=d+12) _ (by simp only [price,depth_ex,Switch.orDepth,Table.depHas];decide)
  rw [Line.rename_ex]
  exact Deriv.exI x a (by simp only [price,depth_ex,depth_rename,Switch.orDepth,Table.depHas];decide)

theorem has (h : Pf Γ (.mem w p) 24) (r : Pf Γ (rowF w τ i y a) 24) :
    Pf Γ (hasF p τ i y a) 60 := by
  refine Goal.witness (P:=andF (.mem 0 p.succ) (rowF 0 τ.succ i.succ y.succ a.succ))
    w ?_ (of_decide_eq_true rfl)
  rw [Line.rename_and,renRow]
  exact (done h).leftRight (done r)

/-- The source and the refinement determine the used indices. -/
def Stays (Γ : List (HF.Formula n)) (b p t q r : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ i w y a, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (used (f p) (f t) τ i) 0 → Pf Δ (.mem w (f q)) 24 →
      Pf Δ (rowF w τ i y a) 24 → Pf Δ (.mem w (f r)) (2^230)

theorem Stays.map (a : Stays Γ b p t q r) (j : Force.extend f Γ Δ) :
    Stays Δ (f b) (f p) (f t) (f q) (f r) := fun k => a (comp j k)

theorem onFire (h : Pf Γ (fires g z τ s i y) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ w a, Pf Δ (.mem w (f z)) 24 → Pf Δ (rowF w (f τ) (f i) (f y) a) 24 →
        Pf Δ (tripleF (f g) (f τ) (f s) a) 24 →
        Pf Δ (fires (f g) (f x) (f τ) (f s) (f i) (f y)) d) :
    Pf Γ (fires g x τ s i y) (max d 24+96) := by
  let P := andF (hasF z.succ τ.succ i.succ y.succ 0) (tripleF g.succ τ.succ s.succ 0)
  let Q := andF (.mem 0 z.succ.succ) (rowF 0 τ.succ.succ i.succ.succ y.succ.succ 1)
  have k := added Q (P :: Γ.map (rename Fin.succ))
  have u := Hit.mk h (Order.Compose.small (dep_fire ..))
  have v := u.opened.left.opened
  have w := body (comp (added P Γ) k) 0 1 v.left.pf v.right.pf (carry k u.opened.right.pf)
  apply pad (d:=max 0 (max 24 d+48)+48) _ (by omega)
  refine u.elim (e:=max 24 d+48) ?_ (Order.Compose.small (dep_fire ..))
  exact u.opened.left.elim (p:=rename Fin.succ (fires g x τ s i y)) (e:=d) (done w)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
