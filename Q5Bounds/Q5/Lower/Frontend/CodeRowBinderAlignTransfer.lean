import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize

/-! # Applying the comparison table to a shifted assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open DecoderArithmetic (Build done)
variable {V : Fin n}

def assigns (U T N z t : Fin n) :=
  ex (andF (.mem 0 U.succ) (andF (oldFree T.succ 0 t.succ N.succ)
    (oldHead T.succ 0 t.succ z.succ)))

theorem assignsSize (U T N z t : Fin n) : depth (assigns U T N z t) ≤ 860 := by
  have a := matchSize U.succ T.succ N.succ z.succ 0 t.succ
  simp only [matchAt,assigns,depth_and,depth,depth_ex] at a ⊢
  omega

theorem assignsMap (f : Fin n → Fin m) :
    rename f (assigns U T N z t) = assigns (f U) (f T) (f N) (f z) (f t) := by
  rw [assigns,Line.rename_ex,Line.rename_and,rename,Line.rename_and,freeMap,headMap]
  rfl

theorem emptyBand (h : Pf Γ (empty z) 0) (T s t : Fin n) :
    Pf Γ (oldBound T s t z) 24 := by
  let B := HF.Formula.mem 0 z.succ
  let E := (port 0 0 T.succ s.succ t.succ 0 0).imp .bot
  have eq : Pf (B :: Γ.map (rename Fin.succ)) (empty z.succ) 0 := Strong.raise B h
  have bad : Pf (B :: Γ.map (rename Fin.succ)) .bot 3 :=
    ((eq.allE 0).mp (Deriv.hyp (p:=B) List.mem_cons_self)).enlarge
      (of_decide_eq_true rfl) le_rfl
  have sz := portDepth (k:=0) (k':=0) (by decide) (by decide) T.succ s.succ t.succ 0 0
  apply (extra E bad).impI.classical.impI.allI.enlarge _ (by decide)
  simp only [E,B,price,Strong.K,depth]
  omega

theorem reassignSize (U D V a x t : Fin n) : depth (reassign U D V a x t) ≤ 500 := by
  simp only [reassign,depth_ex,depth_and,depth,satDepth]
  decide

theorem reassignMap (f : Fin n → Fin m) :
    rename f (reassign U D V a x t) = reassign (f U) (f D) (f V) (f a) (f x) (f t) := by
  rw [reassign,Line.rename_ex,Line.rename_and,rename,rename,satMap,satMap]
  rfl

theorem atDepthZero (E : Order.EqEnv Γ) (aliasEq : Pf Γ (.eq V U) 145)
    (ez : Pf Γ (empty z) 0) (live : Pf Γ (.mem t U) 8192)
    (u : Pf Γ (compare true U T D N z a x) d)
    (w : Pf Γ (assigns U T N z t) e) :
    Pf Γ (reassign U D V a x t) (max d e + 10000) := by
  let R := andF (HF.Formula.mem 0 U.succ) (andF (oldFree T.succ 0 t.succ N.succ)
    (oldHead T.succ 0 t.succ z.succ))
  let Δ := R :: Γ.map (rename Fin.succ)
  have tR := assignsSize U T N z t
  change depth (ex R) ≤ 860 at tR
  have r : Pf Δ R 0 := get List.mem_cons_self
  have sr : depth R ≤ 4000 := by rw [depth_ex] at tR; omega
  have l := r.left (fit sr)
  have q := r.right (fit sr)
  have s : depth (andF (oldFree T.succ 0 t.succ N.succ)
      (oldHead T.succ 0 t.succ z.succ)) ≤ 4000 := by
    unfold R at sr
    rw [depth_and] at sr
    omega
  have m := (done l).and ((done (Strong.raise R live)).and
    ((done (q.left (fit s))).and ((done (emptyBand (z:=z.succ)
      (Strong.raise R ez) T.succ 0 t.succ)).and (done (q.right (fit s))))))
  have a₀ : Pf Δ (matchAt U.succ T.succ N.succ z.succ 0 t.succ) 8240 :=
    m (fit ((matchSize ..).trans (by decide)))
  have v := Strong.raise R u
  rw [compareMap] at v
  have b := compareUse v a₀
  change Pf Δ (law (sat U.succ D.succ a.succ 0)
    (sat U.succ D.succ x.succ t.succ)) _ at b
  have g := b.left (fit (by simp only [depth_and,depth,satDepth]; decide))
  have k := E.map (bind Γ R)
  have l' := ap (Order.AtRank.mem (by decide) k (Order.AtRank.refl (by decide) k 0)
    (Order.AtRank.symm (by decide) k (Strong.raise R aliasEq))) l
  have sz := reassignSize U D V a x t
  have out : Pf Δ (rename Fin.succ (reassign U D V a x t)) (max d 8240+10+24+24+12) := by
    rw [reassignMap]
    apply Deriv.exI 0 _ (fit ((reassignSize ..).trans (by decide)))
    rw [Line.rename_and,rename,rename,satMap,satMap]
    apply pad (l'.andI g (fit (by simp only [depth_and,depth,satDepth]; decide)))
    omega
  exact pad (w.exE (q:=reassign U D V a x t) out (room (tR.trans (by decide)))
    (room (sz.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
