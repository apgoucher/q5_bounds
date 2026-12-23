import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBits

/-! # A single tagged move with one designated bit -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Source.Forcing.Realize (branch)
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests
variable {P Q : HF.Formula 4} {i t : Fin n}

def payload (P : HF.Formula 4) (x y z w : Fin n) :=
  rename (NameTests.four x y z w) P

theorem renPayload (P : HF.Formula 4) (f : Fin n → Fin m) (x y z w : Fin n) :
    rename f (payload P x y z w) = payload P (f x) (f y) (f z) (f w) := by
  rw [payload,payload,Line.rename_comp,Source.Forcing.Realize.four_map]

def tagBody (P Q : HF.Formula 4) (i x t y z w : Fin n) :=
  andF (ordered i x t) (fork i (payload P x y z w) (payload Q x y z w))

theorem renBody (f : Fin n → Fin m) (P Q : HF.Formula 4) (i x t y z w : Fin n) :
    rename f (tagBody P Q i x t y z w) = tagBody P Q (f i) (f x) (f t) (f y) (f z) (f w) := by
  simp only [tagBody,fork,orF,LaverWA0.VonNeumannArithmetic.neg,Line.rename_and,rename,renPayload]
  rfl

theorem branchBody (P Q : HF.Formula 4) (t y z w : Fin n) :
    payload (Source.Forcing.Realize.branch P Q) t y z w = ex (ex
      (tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w))) := by
  simp only [payload,Source.Forcing.Realize.branch,Line.rename_ex,Line.rename_and,orF,LaverWA0.VonNeumannArithmetic.neg,rename,
    Line.rename_comp,Source.Forcing.Realize.four_map,tagBody,fork]
  rfl

private theorem bodyDepth (s : depth P ≤ 470) (r : depth Q ≤ 470) :
    depth (tagBody P Q i x t y z w) ≤ 500 := by
  have k := forkDepth i (show depth (payload P x y z w) ≤ 470 from (depth_rename ..).le.trans s)
    (show depth (payload Q x y z w) ≤ 470 from (depth_rename ..).le.trans r)
  have a : depth (ordered i x t) = 19 := rfl
  rw [tagBody,depth_and]
  omega

theorem pack (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool)
    (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (p : Pf Γ (payload (if j then Q else P) x y z w) h) :
    Pf Γ (payload (Source.Forcing.Realize.branch P Q) t y z w) (h+88) := by
  have q : Pf Γ (if j then payload Q x y z w else payload P x y z w) h := by
    cases j <;> exact p
  have a := putBit (a:=payload P x y z w) (b:=payload Q x y z w) i ((depth_rename ..).le.trans s) ((depth_rename ..).le.trans r) j l q
  have d : depth (tagBody P Q i x t y z w) ≤ 500 := bodyDepth s r
  have g : Pf Γ (tagBody P Q i x t y z w) (h+64) := by
    exact Force.pad (o.andI a (show price (tagBody P Q i x t y z w) ≤ K by unfold price K; omega))
      (by omega)
  rw [branchBody]
  have u : depth (tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w)) ≤ 500 :=
    bodyDepth s r
  refine Deriv.exI i ?_ (by simp only [price,K,depth_ex]; omega)
  rw [Line.rename_ex,renBody]
  refine Deriv.exI x ?_ ?_
  · rw [renBody]
    exact g
  rw [price,depth_ex]
  exact Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (bodyDepth s r) 3)) 24)
    (by decide)

private theorem readBody {i' : Fin n} (s : depth P ≤ 470) (r : depth Q ≤ 470)
    (j : Bool) (d : EqEnv Γ) (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (body : Pf Γ (tagBody P Q i' x' t y z w) 0) :
    Pf Γ (payload (if j then Q else P) x y z w) (h+8192) := by
  let A := ordered i x t
  let B := ordered i' x' t
  let Ξ := B :: A :: Γ
  have f := (d.push A).push B
  have eq := f.injective (x:=i) (y:=x) (w:=t) (u:=i') (v:=x')
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have iEq := f.substitute (flag 0 j : HF.Formula 1) ((flagDepth ..).trans (by decide))
    (fun _ => i) (fun _ => i') (fun _ => eq.1)
  have iL : Pf Ξ ((flag i j).imp (flag i' j)) (496+69+12*depth (flag (0:Fin 1) j)) := by
    cases j <;> exact iEq
  have m := Force.ap iL (extra B (extra A l))
  have bound := flagDepth (0 : Fin 1) j
  have il : Pf Ξ (flag i' j) (h+620) := Force.pad m (by omega)
  have c : price (tagBody P Q i' x' t y z w) ≤ K := by
    have g : depth (tagBody P Q i' x' t y z w) ≤ 500 := bodyDepth s r
    unfold price K; omega
  unfold tagBody at body
  have v := extra B (extra A (body.right c))
  let S := if j then Q else P
  have sd : depth S ≤ 470 := by unfold S; split <;> assumption
  have z' : Pf Ξ (payload S x' y z w) (h+684) := by
    have z' := getBit (a:=payload P x' y z w) (b:=payload Q x' y z w)
      i' ((depth_rename ..).le.trans s) ((depth_rename ..).le.trans r) j il
      (Force.pad v (by omega))
    unfold S
    cases j <;> exact z'
  have pass := f.substitute S (sd.trans (by decide))
    (NameTests.four x' y z w) (NameTests.four x y z w) (d:=501) (by
      refine Fin.cases (f.symm eq.2) (fun k => ?_)
      exact Force.pad (f.refl (three y z w k)) (by decide))
  have q := Force.ap pass z'
  apply (o.cut ((extra A (body.left c)).cut q)).enlarge _ (by omega)
  have da : depth A = 19 := rfl
  have db : depth B = 19 := rfl
  unfold A at da
  unfold B at db
  simp only [price,K,depth,depth_rename]
  omega

theorem unpack (s : depth P ≤ 470) (r : depth Q ≤ 470) (j : Bool)
    (d : EqEnv Γ) (l : Pf Γ (flag i j) h) (o : Pf Γ (ordered i x t) h)
    (a : Pf Γ (payload (Source.Forcing.Realize.branch P Q) t y z w) h) :
    Pf Γ (payload (if j then Q else P) x y z w) (h+8288) := by
  rw [branchBody] at a
  let A := tagBody P Q 1 0 (twoMore t) (twoMore y) (twoMore z) (twoMore w)
  let Λ := ex A :: Γ.map (rename Fin.succ)
  let Ξ := A :: Λ.map (rename Fin.succ)
  have u := Force.comp (added (ex A) Γ) (added A Λ)
  have lf : Pf Ξ (flag (twoMore i) j) h := by cases j <;> exact carry u l
  have z' := readBody s r j (d.map u) lf
    (show Pf Ξ (ordered (twoMore i) (twoMore x) (twoMore t)) h from carry u o)
    (show Pf Ξ A 0 from get List.mem_cons_self)
  let S := if j then Q else P
  have goal : Pf Ξ (rename Fin.succ (rename Fin.succ (payload S x y z w))) (h+8192) := by
    rw [renPayload,renPayload]
    exact z'
  have f : Pf Λ (ex A) 0 := get List.mem_cons_self
  have sb : depth A ≤ 500 := bodyDepth s r
  have sk : depth S ≤ 470 := by unfold S; split <;> assumption
  have c := f.exE (q:=rename Fin.succ (payload S x y z w)) goal
    (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,payload,depth_rename]; omega)
  have q : Pf Γ (ex (ex A)) h := a
  exact Force.pad (q.exE (q:=payload S x y z w) c
    (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,payload,depth_rename]; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
