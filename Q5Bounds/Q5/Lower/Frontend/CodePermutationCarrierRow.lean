import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition

/-! # Reading a prescribed row through a condition permutation

Open the forward half of the graph's covering law. A source row rules out
the non-row disjunct. Comparing two decompositions of that row identifies
all four input fields, so the surviving witness gives the image row, the
index swap, and the recursive graph edge on the original antecedent.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in relationF dep_relation stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done raw renRaw depthRaw)
open Q5Bounds.Choice.SetForcing.Term (consistentF rowF)
open Decide
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b C D F G M S g x x' y y' : Fin n}

open private matchesRow matchesDepth from Q5Bounds.Q5.Lower.Frontend.CodePermutationCondition
variable {p q w v a i τ j z t l r u : Fin n} {Q P : HF.Formula n}

private def rest (F S v τ i y a j z : Fin n) :=
  andF (rowF v τ j y z) (andF (swap S τ i j) (entry F a z))

private theorem restDepth (F S v τ i y a j z : Fin n) :
    depth (rest F S v τ i y a j z) ≤ 90 := by
  simp only [rest,depth_and,rowDepth,Switch.swapDepth,entryDepth]; decide

private theorem reindex (E : EqEnv Γ)
    (tt : Pf Γ (.eq t τ) 2048) (ii : Pf Γ (.eq l i) 2048)
    (yy : Pf Γ (.eq r y) 2048) (aa : Pf Γ (.eq u a) 2048)
    (h : Pf Γ (rowMatch F S w v t l r u j z) 0) :
    Pf Γ (rest F S v τ i y a j z) 16000 := by
  have a0 := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  have a1 : Pf Γ (rowF v τ j y z) (max 2048 48 + 12200) :=
    changeTwo E (rowF (2 : Fin 5) 0 3 1 4) (by rw [rowDepth]; decide)
      (three v j z) tt yy a0.right.left.pf
  have a2 : Pf Γ (swap S τ i j) (max 2048 72 + 12200) :=
    changeTwo E (swap (2 : Fin 4) 0 1 3) (by rw [Switch.swapDepth]; decide)
      (two S j) tt ii a0.right.right.left.pf
  have a3 : Pf Γ (entry F a z) (max 2048 72 + 12200) :=
    changeFirst E (entry (1 : Fin 3) 0 2) (by rw [entryDepth]; decide)
      (two F z) aa a0.right.right.right.pf
  exact pad (a1.andI (a2.andI a3 (by
    simp only [price,depth_and,Switch.swapDepth,entryDepth]; decide))
    (by simp only [price,depth_and,rowDepth,Switch.swapDepth,entryDepth]; decide)) (by decide)

private theorem align (E : EqEnv Γ) (row : Pf Γ (rowF w τ i y a) 24)
    (h : Pf Γ (rowMatch F S w v t l r u j z) 0) :
    Pf Γ (rest F S v τ i y a j z) 17000 := by
  have a0 := Hit.mk h ((rowMatchDepth ..).le.trans (by decide))
  refine pad (openRow (Q:=rest F S v τ i y a j z) a0.left.pf
    ((restDepth ..).trans (by decide)) (e:=16500) ?_) (by decide)
  intro m Δ f c p q old
  have row' : Pf Δ (rowF (f w) (f τ) (f i) (f y) (f a)) 24 := carry c row
  refine pad (openRow (Q:=rest (f F) (f S) (f v) (f τ) (f i) (f y) (f a) (f j) (f z))
    row' ((restDepth ..).trans (by decide)) (e:=16000) ?_) (by decide)
  intro k Ξ g c' p' q' src
  have ext := comp c c'
  have E' := E.map ext
  obtain ⟨tt,ii,yy,aa⟩ := (old.map c').compare src E'
  exact reindex (F:=g (f F)) (S:=g (f S)) (v:=g (f v)) (w:=g (f w))
    (j:=g (f j)) (z:=g (f z)) E' tt ii yy aa (carry ext h)

private theorem matched (r : Pf Γ (member .condition F S w v) 24)
    (row : Pf Γ (rowF w τ i y a) 24) : Pf Γ (matchesRow F S w v) 256 := by
  let N := (matchesRow F S w v).imp .bot
  have t : Pf Γ (orF (matchesRow F S w v) (andF (.eq w v) ((isRow w).imp .bot))) 24 := r
  have k := ap (extra N t) (get (d:=0) List.mem_cons_self)
  have a0 := k.right (by simp only [price,depth_and,depth,isRowDepth]; decide)
  have bad := ap a0 (extra N (rowImpl row))
  apply bad.impI.classical.enlarge
  · simp only [N,price,depth,matchesDepth]; decide
  · decide

private theorem openRows {A : HF.Formula (n+6)} (h : Pf Γ (ex (ex (ex (ex (ex (ex A)))))) d)
    (ha : depth A ≤ 1000) (hq : depth Q ≤ 4000)
    (body : ∀ {Δ : List (HF.Formula (n+6))}, Force.extend up6 Γ Δ →
      Pf Δ A 0 → Pf Δ (rename up6 Q) e) :
    Pf Γ Q (max d e+288) := by
  refine pad (openPair (Q:=Q) h (by simp only [depth_ex]; omega) hq (e:=e+192) ?_) (by omega)
  intro Θ i p
  refine pad (openPair (Q:=rename (Fin.succ ∘ Fin.succ) Q) p
    (by simp only [depth_ex]; omega) (by rw [depth_rename]; omega) (e:=e+96) ?_) (by omega)
  intro Ξ k b
  rw [Line.rename_comp]
  refine pad (openPair (Q:=rename up4 Q) b (ha.trans (by decide))
    (by rw [depth_rename]; omega) (e:=e) ?_) (by omega)
  intro Λ l u
  rw [Line.rename_comp]
  exact body (comp i (comp k l)) u

private theorem put (h : Pf Γ P d) (s : depth P ≤ 430) (q : depth Q ≤ 4000)
    (body : Pf (P :: Γ) Q e) : Pf Γ Q (max d e+3) := by
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

private theorem release (mem : Pf Γ (.mem v p) 24)
    (h : Pf Γ (rest F S v τ i y a j z) 17000) (s : depth Q ≤ 4000)
    (body : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (.mem v p) 0 →
      Pf Δ (rowF v τ j y z) 0 → Pf Δ (swap S τ i j) 0 → Pf Δ (entry F a z) 0 → Pf Δ Q d) :
    Pf Γ Q (max d 20000+20) := by
  have t := Hit.mk h ((restDepth ..).trans (by decide))
  let A := HF.Formula.mem v p
  let B := rowF v τ j y z
  let C := swap S τ i j
  let D := entry F a z
  have ext := comp (plusHyp Γ A) (comp (plusHyp (A::Γ) B)
    (comp (plusHyp (B::A::Γ) C) (plusHyp (C::B::A::Γ) D)))
  have b := body ext (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have c := put (extra C (extra B (extra A t.right.right.pf)))
    (by rw [entryDepth]; decide) s b
  have e := put (extra B (extra A t.right.left.pf)) (by rw [Switch.swapDepth]; decide) s c
  have g := put (extra A t.left.pf) (by rw [rowDepth]; decide) s e
  exact pad (put mem (of_decide_eq_true rfl) s g) (by omega)

theorem byRow (E : EqEnv Γ) (h : Pf Γ (graph .condition F M S) 0)
    (u : Pf Γ (entry F q p) 512) (mem : Pf Γ (.mem w q) 24)
    (row : Pf Γ (rowF w τ i y a) 24) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v j a', Pf Δ (.mem v (f p)) 0 → Pf Δ (rowF v (f τ) j (f y) a') 0 →
        Pf Δ (swap (f S) (f τ) (f i) j) 0 → Pf Δ (entry (f F) (f a) a') 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max d (2^150)+1000) := by
  have k := forward (readCovers E h u) (pad mem (by decide))
  have small : depth (andF (HF.Formula.mem 0 p.succ)
      (member .condition F.succ S.succ w.succ 0)) ≤ 430 := by
    have t := depMember .condition F.succ S.succ w.succ 0
    simp only [depth_and,depth]; omega
  refine pad (openAt k (small.trans (by decide)) (s.trans (by decide))
    (e:=max d 20000+400) ?_) (by omega)
  intro Δ l obj
  have v := Hit.mk obj small
  have row' : Pf Δ (rowF w.succ τ.succ i.succ y.succ a.succ) 24 := carry l row
  have t := matched v.right.pf row'
  refine pad (openRows (Q:=rename Fin.succ Q) t (by rw [rowMatchDepth]; decide)
    (by rw [depth_rename]; exact s) (e:=max d 20000+20) ?_) (by omega)
  intro Θ c m
  have r := comp l c
  have a0 := align (w:=up6 w.succ) (τ:=up6 τ.succ) (i:=up6 i.succ) (y:=up6 y.succ) (a:=up6 a.succ)
    (E.map r) (carry r row) m
  rw [Line.rename_comp]
  refine release (p:=up6 p.succ) (carry c v.left.pf) a0 (by rw [depth_rename]; exact s) ?_
  intro Ξ k mem' row'' swap' edge
  have l' := comp r k
  exact body (f:=id ∘ (up6 ∘ Fin.succ)) (Δ:=Ξ) l' (up6 0) 1 0 mem' row'' swap' edge

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
