import Q5Bounds.Q5.Lower.Frontend.CodeTotalInterface
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # Forming the image set inside a prescribed level

Separate the matched values of members of x on U. Each input only has
to admit one match at the given level. The separated set supplies both
covers even before the uniqueness proof for the action is available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF Hit Goal done Ground level bounded boundedDepth inOfMem
  memOfIn renLevel renUniform)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T U ν x y v w : Fin n} {t : Target} {Q : HF.Formula n}

private def matched (t : Target) (G T x w : Fin n) :=
  ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))

/-- Slot order is w, G, T, x. The bounding set U is provided by Separation. -/
def imagePredicate (t : Target) : HF.Formula 4 := matched t 1 2 3 0

private def selected (t : Target) (G T x U y : Fin n) :=
  HF.Formula.all (iffF (.mem 0 y.succ)
    (andF (.mem 0 U.succ) (matched t G.succ T.succ x.succ 0)))

private theorem renMatched (f : Fin n → Fin m) :
    rename f (matched t G T x w) = matched t (f G) (f T) (f x) (f w) := by
  simp only [matched,Line.rename_ex,Line.rename_and,rename,renMember]
  rfl

private theorem renSelected (f : Fin n → Fin m) :
    rename f (selected t G T x U y) = selected t (f G) (f T) (f x) (f U) (f y) := by
  simp only [selected,iffF,Line.rename_and,rename,renMatched]
  rfl

private theorem matchedDepth (t : Target) (G T x w : Fin n) :
    depth (matched t G T x w) ≤ 210 := by
  have := depMember t G.succ T.succ 0 w.succ
  simp only [matched,depth_ex,depth_and,depth]
  omega

theorem imageDepth (t : Target) : depth (imagePredicate t) ≤ 1000 :=
  (matchedDepth t (1 : Fin 4) 2 3 0).trans (by decide)

private theorem selectedDepth (t : Target) (G T x U y : Fin n) :
    depth (selected t G T x U y) ≤ 230 := by
  have := matchedDepth t G.succ T.succ x.succ 0
  simp only [selected,iffF,depth_and,depth]
  omega

private theorem atSelection (h : Pf Γ (selected t G T x U y) 0) (w : Fin n) :
    Hit Γ (iffF (.mem w y) (andF (.mem w U) (matched t G T x w))) 2 := by
  have q := (Hit.mk h ((selectedDepth ..).trans (by decide))).atSlot w
  simp only [iffF,Line.rename_and,rename,renMatched] at q
  exact q

private theorem separateImage (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (G T x U : Fin n) :
    Pf Γ (ex (selected t G.succ T.succ x.succ U.succ 0)) 8 := by
  have r := PathSeparate.reopen (imagePredicate t) (by decide) (imageDepth t) U (three G T x) sep
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at r
  rw [imagePredicate,renMatched] at r
  exact r

private theorem putMatch (h : Pf Γ (.mem v x) 0)
    (a : Pf Γ (member t G T v w) 24) : Pf Γ (matched t G T x w) 60 := by
  refine Goal.witness v ?_ ((matchedDepth ..).trans (by decide))
  rw [Line.rename_and,rename,renMember]
  exact (done h).leftRight (done a)

private theorem chosen (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24) (a : Pf Γ (selected t G T x U y) 0)
    (vIn : Pf Γ (.mem v x) 0) (u : Pf Γ (image t G T ν v) (2^230)) :
    Goal Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0))) (2^230+48) := by
  have z := Hit.mk u ((imageSize ..).trans (by decide))
  have i := Order.added (andF (GraphKit.Orders.inLevelF 0 ν.succ)
    (member t G.succ T.succ v.succ 0)) Γ
  have h := carry i a
  have l := carry i lev
  have s := (k.uniformAt o).map i
  rw [renSelected] at h
  rw [renLevel] at l
  rw [renUniform] at s
  have b : Pf _ (.mem 0 U.succ) (2^140) :=
    pad (memOfIn s l z.opened.left.pf) (by decide)
  have p := putMatch (v:=v.succ) (x:=x.succ) (w:=0) (carry i vIn) z.opened.right.pf
  have q := (atSelection h 0).right.ap ((done b).leftRight (done p) (by
    have := matchedDepth t G.succ T.succ x.succ 0
    rw [depth_and,depth]
    omega))
  refine z.elim (e:=2^140+61) ?_
  rw [Line.rename_ex]
  refine Goal.witness 0 ?_
  simp only [Line.rename_and,rename,renMember]
  exact (done q.pf).leftRight (done z.opened.right.pf)

private theorem properties (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24) (h : Pf Γ (selected t G T x U y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f x)) 0 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (bounded y ν) (2^231) ∧ Pf Γ (covers t G T x y) (2^231) := by
  have i := Order.added (.mem 0 x.succ) Γ
  have j := Order.added (.mem 0 y.succ) Γ
  have a := (Hit.mk h ((selectedDepth ..).trans (by decide))).fresh.left.start
  have l := carry j lev
  rw [renLevel] at l
  have r := inOfMem l a.left.pf
  have u := go i 0 (get List.mem_cons_self)
  have b := carry i h
  have c := carry i lev
  rw [renSelected] at b
  rw [renLevel] at c
  have f := chosen (v:=0) (ν:=ν.succ) (k.map i) (carry i o) c b (get List.mem_cons_self) u
  exact ⟨pad ((done r).imp.all ((boundedDepth ..).trans (by decide))) (by decide),
    pad (f.imp.all.leftRight (done a.right.pf).imp.all ((depCovers ..).trans (by decide)))
      (by decide)⟩

theorem bySeparation (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (lev : Pf Γ (level ν U) 24)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (.mem v (f x)) 0 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230))
    (s : depth Q ≤ 400)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (bounded y (f ν)) (2^231) → Pf Δ (covers t (f G) (f T) (f x) y) (2^231) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^231)+500) := by
  refine pad (openAt (e:=d) (Q:=Q) (separateImage sep G T x U)
    ((selectedDepth ..).trans (by decide)) (s.trans (by decide)) ?_) (by omega)
  intro Θ i h
  have l := carry i lev
  rw [renLevel] at l
  have r := properties (ν:=ν.succ) (k.map i) (carry i o) l h (fun j => go (comp i j))
  exact body i 0 r.1 r.2

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
