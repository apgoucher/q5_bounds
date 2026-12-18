import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseName
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # The six witnesses for a reversed condition row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Q5Bounds.Choice.SetForcing.Term (rowF)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open Order.Compose (Hit Goal done)
namespace Reverse
variable {τ i j : Fin n}

private abbrev matchesRow (G T x y : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 G) (up6 T) (up6 x) (up6 y) 5 4 3 2 1 0))))))

private theorem matchesDepth (G T x y : Fin n) : depth (matchesRow G T x y) = 66 := by
  simp only [matchesRow,depth_ex,rowMatchDepth]

private theorem repack (h : Pf Γ (rowMatch G T v w τ i y a j b) d) :
    Pf Γ (matchesRow G T v w) (d+72) := by
  let l := Prepared.shiftSlots n 6
  let r := rowMatch (l G) (l T) (l v) (l w) 5 4 3 2 1 0
  let σ : Fin (n+6) → Fin n := Fin.cases b (Fin.cases j (Fin.cases a
    (Fin.cases y (Fin.cases i (Fin.cases τ id)))))
  have u : Pf Γ (rename σ r) d := h
  have priceOk : price (Prepared.telescope n 6 r) ≤ K := by
    simp only [price,K,Prepared.telescopeDepth,r,rowMatchDepth]; decide
  have z := Prepared.closeBlock (r:=n) (m:=6) (f:=σ) (u:=r) u priceOk
  rw [show σ ∘ l = id from funext (fun i => rfl),renameId] at z
  exact z

private theorem turnEntry (E : EqEnv Γ) (L : Pf Γ (layer 4 G v) 1024)
    (r : Pf Γ (rowF v τ i y a) 24) (k : Pf Γ (entry G a b) 72) :
    Pf Γ (entry G b a) 2100 := by
  refine pad (openRow (Q:=entry G b a) r (by rw [entryDepth]; decide) (e:=2000) ?_) (by decide)
  intro m Δ f j p q x
  have h := carry j L
  rw [renLayer] at h
  have u := (descendParts (a:=2) (d:=0) (by decide) (E.map j) h (pad x.root (by decide))).2
  have z := (descendParts (a:=0) (d:=300) (by decide) (E.map j) u (pad x.right (by decide))).2
  exact pad (reverseUse (G:=f G) (x:=f a) (y:=f b) z (carry j k)) (by decide)

private theorem switchRow (s : Swaps Γ T) (L : Pf Γ (layer 4 G v) 1024)
    (r : Pf Γ (rowMatch G T v w τ i y a j b) 0) : Pf Γ (matchesRow G T w v) (2^200+144) := by
  have u := Hit.mk r ((rowMatchDepth ..).le.trans (by decide))
  have e := turnEntry s.eq L u.left.pf (b:=b) u.right.right.right.pf
  have k := s.reverse (τ:=τ) (i:=i) (j:=j) (pad u.right.right.left.pf (by decide))
  apply repack (τ:=τ) (i:=j) (j:=i) (y:=y) (a:=b) (b:=a) (d:=2^200+72)
  exact (done u.right.left.pf).leftRight ((done u.left.pf).leftRight
    ((done k).leftRight (done e))) ((rowMatchDepth ..).le.trans (by decide))

theorem conditionCase (s : Swaps Γ T) : Member Γ .condition G T := by
  intro m Δ f i x y L r
  let P := matchesRow (f G) (f T) x y
  let Q := matchesRow (f G) (f T) y x
  refine pad (reverseBranch (P:=P) (Q:=Q) (x:=x) (y:=y) (s.eq.map i)
    (isRow 0) (by rw [isRowDepth]; decide)
    ((depMember .condition (f G) (f T) x y).trans (by decide))
    ((depMember .condition (f G) (f T) y x).trans (by decide))
    r (e:=2^200+432) ?_) (by decide)
  have v := plusHyp Δ P
  have k : Pf (P :: Δ) P 0 := get List.mem_cons_self
  refine pad (openSix (Q:=Q) k (e:=2^200+144) (by rw [rowMatchDepth]; decide)
    (by unfold Q; rw [matchesDepth]; decide) ?_) (by decide)
  intro Θ j a
  have u := carry j (extra P L)
  rw [renLayer] at u
  exact switchRow (s.map (comp i (comp v j))) u (w:=up6 y)
    (τ:=5) (i:=4) (y:=3) (a:=2) (j:=1) (b:=0) a

end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
