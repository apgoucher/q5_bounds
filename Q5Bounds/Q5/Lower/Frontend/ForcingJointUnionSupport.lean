import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionIndex

/-! # The union of the final and early conditions is a support -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

theorem rawJoin (k : Inputs Γ) (c₀ : Pf Γ (cover x y z) 256)
    (h : Hit Γ (raw x) 72) (j : Hit Γ (raw y) 72) : Pf Γ (raw z) (2^110+224) := by
  let p := HF.Formula.mem 0 z.succ
  let f := added p Γ
  have cv : Pf (p :: Γ.map (rename Fin.succ)) (cover x.succ y.succ z.succ) 256 := carry f c₀
  have s₀ := coverAt (w:=0) cv (get List.mem_cons_self)
  have h₁ := h.shiftRaw (Force.comp f (push _ (.mem 0 x.succ)))
  have h₂ := j.shiftRaw (Force.comp f (push _ (.mem 0 y.succ)))
  have size := small (depthRaw z)
  rw [rawEq,depth_and] at size
  have sz : depth (hasType (0 : Fin (n+1))) ≤ 430 := by
    simp only [allTyped,depth] at size
    omega
  have typed := Decide.Graph.casesOr s₀ sz
    (h₁.typeAt (w:=0) (get (d:=0) List.mem_cons_self)).pf
    (h₂.typeAt (w:=0) (get (d:=0) List.mem_cons_self)).pf
  have r := added (regularF 0) Γ
  have a := combineRank (s:=0) (x:=x.succ) (y:=y.succ) (z:=z.succ) (k.map r)
    (carry r c₀) (ordOfReg (get List.mem_cons_self))
    h.fields.right.left.fresh.start j.fields.right.left.fresh.start
  have b := added (coordinateF 0) Γ
  have c := combineIndex (s:=0) (x:=x.succ) (y:=y.succ) (z:=z.succ) (k.map b)
    (carry b c₀) (ordOfReg (regularAt (get List.mem_cons_self)))
    h.fields.right.right.fresh.start j.fields.right.right.fresh.start
  have v := (done typed).imp.all.leftRight (a.imp.all.leftRight c.imp.all)
  have sm := small (depthRaw z)
  rw [rawEq] at sm ⊢
  exact v sm

open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open Atoms.Equation (join Unions makeSet openOne)
open Measure.Pinned (joint)
variable {p : Fin n} {α : Fin 19 → Fin n}

private theorem everyRow (k : Ground Γ) (o : Pf Γ (ordinalFormula b) 48)
    (ix : Pf Γ (inLevelF x b) 24) (iy : Pf Γ (inLevelF y b) (2^100+1024))
    (cv : Pf Γ (cover x y z) 256) (m : Pf Γ (.mem w z) 0) :
    Pf Γ (inLevelF w b) (2^100+2244) := by
  let l := HF.Formula.mem w x
  let r := HF.Formula.mem w y
  exact Decide.Graph.casesOr (coverAt cv (pad m (by decide))) (small (dep_in ..))
    (Decide.NameChild.down (k.push l) (extra l o) (extra l ix) (get (d:=0) List.mem_cons_self))
    (Decide.NameChild.down (k.push r) (extra r o) (extra r iy) (get (d:=0) List.mem_cons_self))

private theorem allRows (k : Ground Γ) (o : Pf Γ (ordinalFormula b) 48)
    (ix : Pf Γ (inLevelF x b) 24) (iy : Pf Γ (inLevelF y b) (2^100+1024))
    (cv : Pf Γ (cover x y z) 256) (h : Hit Γ (rank z b u) 24) :
    Pf Γ (bounded z u) (2^100+2251) := by
  let p := HF.Formula.mem 0 z.succ
  have i := added p Γ
  have ord := carry i o
  rw [renOrd] at ord
  have a := everyRow (w:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i iy) (carry i cv) (get List.mem_cons_self)
  have b' := (h.fresh.under p).ap (get (d:=0) List.mem_cons_self)
  exact (done (b'.ap a).pf).imp.all (small (boundedDepth ..))

theorem inLevelJoin (k : Ground Γ) (reg : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (ix : Pf Γ (inLevelF x b) 24)
    (iy : Pf Γ (inLevelF y a) 24) (cv : Pf Γ (cover x y z) 256)
    (rawZ : Pf Γ (raw z) (2^110+224)) : Pf Γ (inLevelF z b) (2^110+579) := by
  have o := ordOfReg reg
  have lev := Decide.NameChild.existsLevel ix
  have hy := mono k o lev lt iy
  have ranks₀ := (Hit.mk rawZ (small (depthRaw z))).ranksAt reg
  let P := andF (.mem 0 b.succ) (rank z.succ b.succ 0)
  have i := added P Γ
  have ord := carry i o
  rw [renOrd] at ord
  have u := allRows (u:=0) (z:=z.succ) (k.map i) ord (Rank.carryIn i ix)
    (Rank.carryIn i hy) (carry i cv) ranks₀.opened.right
  have l := lowerOfBound ranks₀.opened.left.pf u
  have low : Pf Γ (lowerBound z b) (2^110+323) := by
    refine ranks₀.elim (e:=2^100+2287) ?_ (small (lowerDepth ..))
    rw [renLower]
    exact done l
  exact fromLower k o lev low

theorem unionSupport (k : Inputs Γ) (reg : Pf Γ (regularF b) 24)
    (lt : Pf Γ (.mem a b) 0) (hi : Pf Γ (stepF g b x x) 0)
    (lo : Pf Γ (stepF g a y c) 0) (both : Pf Γ (doubleton x y p) 0)
    (un : Pf Γ (join p z) 0) : Support Γ b x y z := by
  have E := k.ground.equality
  have cv := pad (coverJoin E both un) (show 175 ≤ 256 by decide)
  have h := unpack hi
  have l := unpack lo
  have uz := rawJoin k cv h.right.right.left l.right.right.left
  have j := inLevelJoin k.ground reg lt h.left.pf l.left.pf cv uz
  exact ⟨pad (subJoin (E.leftMem (pad both (by decide))) un) (by decide),
    pad (subJoin (E.rightMem (pad both (by decide))) un) (by decide),cv,
    pad uz (by decide),pad j (by decide)⟩

/-- Introduce both union witnesses under the open histories and close
them with a conclusion independent of their slots. -/
theorem jointByUnion (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 11)) 24) (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) :
    Pf Γ (joint (finalSite α) x y) (2^245+96) := by
  have pair : pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  have un : Unions Γ := ((headClosed _).map i) _ (unionAtInput _)
  refine openOne (q:=joint (finalSite α) x y) (e:=2^245+48) (makeSet pair x y)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j h
  refine openOne (q:=joint (finalSite (Fin.succ ∘ α)) x.succ y.succ)
    (e:=2^245) ((un.map j).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ l a
  have f₀ := Force.comp j l
  have k := Force.comp i f₀
  have r := carry f₀ reg
  have hs := carry f₀ hist
  rw [renReg] at r
  rw [renameHistory] at hs
  have s := stepCarry f₀ hi
  have t := stepCarry f₀ lo
  have u := unionSupport (p:=1) (z:=0) ((atSetup Ω).map k) r (carry f₀ lt)
    s t (carry l h) a
  have v := (Hit.mk cut (small (GraphKit.Orders.dep_cut ..))).shiftCut f₀
  exact jointAt k hs s t v.pf u

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
