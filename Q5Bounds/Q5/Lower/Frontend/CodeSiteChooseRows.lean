import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
import Q5Bounds.Choice.TermCut

/-! # The mixed row set in the bounded frontend

A source selector p and its image y contribute a row above the head
when its guard is enlarged by p. The old rows are retained literally.
The upper level V bounds Separation, independently of the graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}

def row (B D η e w p y τ i x a b : Fin n) :=
  andF (.mem p B) <| andF (.mem y D) <| andF (entry e p y) <|
  andF (.mem η τ) <| andF (hasF y τ i x a) <|
  andF (unionF a p b) (rowF w τ i x b)

def fresh (B D η e w : Fin n) :=
  let j := shiftSlots n 7
  telescope n 7 (row (j B) (j D) (j η) (j e) (j w) 6 5 4 3 2 1 0)

def selected (H B D η e w : Fin n) := orF (.mem w H) (fresh B D η e w)

def spec (M V H B D η e : Fin n) :=
  HF.Formula.all (iffF (.mem 0 M.succ)
    (andF (.mem 0 V.succ) (selected H.succ B.succ D.succ η.succ e.succ 0)))

def test : HF.Formula 6 := selected 1 2 3 4 5 0

def law := PathSeparate.sepF test

theorem rowMap (j : Fin n → Fin m) :
    rename j (row B D η e w p y τ i x a b) =
      row (j B) (j D) (j η) (j e) (j w) (j p) (j y) (j τ) (j i) (j x) (j a) (j b) := by
  simp only [row,Line.rename_and,rename,Order.renameEntry,renRow,renHas]
  rfl

theorem freshMap (j : Fin n → Fin m) :
    rename j (fresh B D η e w) = fresh (j B) (j D) (j η) (j e) (j w) := by
  simp only [fresh,telescope,Line.rename_ex,rowMap]
  rfl

theorem specMap (j : Fin n → Fin m) :
    rename j (spec M V H B D η e) = spec (j M) (j V) (j H) (j B) (j D) (j η) (j e) := by
  simp only [spec,iffF,selected,orF,Line.rename_and,rename,freshMap]
  rfl

theorem rowSize (B D η e w p y τ i x a b : Fin n) :
    depth (row B D η e w p y τ i x a b) ≤ 100 := by
  simp only [row,depth_and,depth,hasF,rowF,depth_ex,
    Greatest.Permutation.Table.ordDepth,Greatest.Permutation.Table.depEntry,unionF,orF]
  exact of_decide_eq_true rfl

theorem freshSize (B D η e w : Fin n) : depth (fresh B D η e w) ≤ 125 := by
  have h := rowSize (shiftSlots n 7 B) (shiftSlots n 7 D) (shiftSlots n 7 η)
    (shiftSlots n 7 e) (shiftSlots n 7 w) 6 5 4 3 2 1 0
  simp only [fresh,telescopeDepth]; omega

theorem selectedSize (H B D η e w : Fin n) : depth (selected H B D η e w) ≤ 130 := by
  have h := freshSize B D η e w
  simp only [selected,Greatest.Permutation.Switch.orDepth,depth]; omega

theorem specSize (M V H B D η e : Fin n) : depth (spec M V H B D η e) ≤ 150 := by
  have h := selectedSize H.succ B.succ D.succ η.succ e.succ 0
  simp only [spec,iffF,depth,depth_and]; omega

theorem background (h : Background Ω) : Background (closedAtInput law :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup test (by decide)
    ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans (by decide))) (by decide) (by decide)

theorem separate (paid : Order.closed n law ∈ Γ) (V H B D η e : Fin n) :
    Pf Γ (ex (spec 0 V.succ H.succ B.succ D.succ η.succ e.succ)) 12 := by
  let j : Fin 5 → Fin n := Fin.cases H (Fin.cases B (three D η e))
  have z := PathSeparate.reopen test (by decide) ((selectedSize (1 : Fin 6) 2 3 4 5 0).trans
    (by decide)) V j paid
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp,
    test,selected,orF,freshMap] at z
  exact z

structure Guard (Γ : List (HF.Formula n)) (B D η e w p y τ i x a b : Fin n)
    (d : Nat) : Prop where
  selector : Pf Γ (.mem p B) d
  image : Pf Γ (.mem y D) d
  linked : Pf Γ (entry e p y) d
  later : Pf Γ (.mem η τ) d
  source : Pf Γ (hasF y τ i x a) d
  united : Pf Γ (unionF a p b) d
  target : Pf Γ (rowF w τ i x b) d

theorem Guard.map {j : Fin n → Fin m} (h : Guard Γ B D η e w p y τ i x a b d)
    (v : Force.extend j Γ Δ) :
    Guard Δ (j B) (j D) (j η) (j e) (j w) (j p) (j y) (j τ) (j i) (j x) (j a) (j b) d :=
  ⟨carry v h.selector, carry v h.image, carry v h.linked, carry v h.later,
    carry v h.source, carry v h.united, carry v h.target⟩

theorem Guard.build (h : Guard Γ B D η e w p y τ i x a b d) :
    Pf Γ (fresh B D η e w) (d+228) := by
  have k : Goal Γ (row B D η e w p y τ i x a b) (d+144) :=
    ((done h.selector).leftRight ((done h.image).leftRight ((done h.linked).leftRight
      ((done h.later).leftRight ((done h.source).leftRight
        ((done h.united).leftRight (done h.target))))))).raise (by omega)
  let j : Fin (n+7) → Fin n := Fin.cases b (Fin.cases a (Fin.cases x
    (Fin.cases i (Fin.cases τ (Fin.cases y (Fin.cases p id))))))
  let z := shiftSlots n 7
  let Q := row (z B) (z D) (z η) (z e) (z w) 6 5 4 3 2 1 0
  have r : Pf Γ (rename j Q) (d+144) := by
    unfold Q
    rw [rowMap]
    exact k (Order.Compose.small (rowSize ..))
  have z₀ := closeBlock (r:=n) (m:=7) (u:=Q) (f:=j) r
    (fits (Order.Compose.small (freshSize B D η e w)))
  change Pf Γ (rename (j ∘ z) (fresh B D η e w)) _ at z₀
  rw [freshMap] at z₀
  exact z₀

private theorem guardOf (h : Pf Γ (row B D η e w p y τ i x a b) 0) :
    Guard Γ B D η e w p y τ i x a b 144 := by
  have z := Hit.mk h (Order.Compose.small (rowSize ..))
  unfold row at z
  exact ⟨pad z.left.pf (by decide), pad z.right.left.pf (by decide),
    pad z.right.right.left.pf (by decide), pad z.right.right.right.left.pf (by decide),
    pad z.right.right.right.right.left.pf (by decide),
    z.right.right.right.right.right.left.pf, z.right.right.right.right.right.right.pf⟩

theorem withFresh {Q : HF.Formula n} (h : Pf Γ (fresh B D η e w) 0)
    (sm : depth Q ≤ 430)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y τ i x a b, Guard Δ (j B) (j D) (j η) (j e) (j w) p y τ i x a b 144 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+339) := by
  let j := shiftSlots n 7
  let P := row (j B) (j D) (j η) (j e) (j w) 6 5 4 3 2 1 0
  have z : Force.extend j Γ (P :: Γ.map (rename j)) :=
    fun _ p => .tail _ (List.mem_map_of_mem p)
  have u := use z 6 5 4 3 2 1 0 (guardOf (get List.mem_cons_self))
  exact pad (openBlock (n:=n) (m:=7) (u:=P) (v:=Q) h u
    (Order.room (Order.Compose.small (freshSize B D η e w))) (Order.room sm)) (by omega)

theorem atRow (h : Pf Γ (spec M V H B D η e) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w M) (andF (.mem w V) (selected H B D η e w))) 2 :=
  by
    have z := (Hit.mk h (Order.Compose.small (specSize ..))).atSlot w
    simp only [iffF,Line.rename_and,rename,selected,orF,freshMap] at z
    exact z

theorem read (h : Pf Γ (spec M V H B D η e) 0) (v : Pf Γ (.mem w M) d) :
    Hit Γ (selected H B D η e w) (max 26 d + 25) :=
  ((atRow h w).left.ap v).right

theorem retain (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w V) d) (z : Pf Γ (.mem w H) d) :
    Pf Γ (.mem w M) (d+41) := by
  have r : Pf Γ (selected H B D η e w) (d+16) :=
    Greatest.Permutation.Switch.left (B:=fresh B D η e w) z (Order.Compose.small (selectedSize H B D η e w))
  exact pad (ap (atRow h w).right.pf
    ((done v).leftRight (done r) (by
      have s := selectedSize H B D η e w
      simp only [depth_and,depth]; omega))) (by omega)

theorem insert (h : Pf Γ (spec M V H B D η e) 0)
    (v : Pf Γ (.mem w V) d) (z : Guard Γ B D η e w p y τ i x a b d) :
    Pf Γ (.mem w M) (d+255) := by
  have r : Pf Γ (selected H B D η e w) (d+230) :=
    Greatest.Permutation.Switch.right (A:=.mem w H) z.build (Order.Compose.small (selectedSize H B D η e w))
  exact pad (ap (atRow h w).right.pf
    ((done v).leftRight (done r) (by
      have s := selectedSize H B D η e w
      simp only [depth_and,depth]; omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
