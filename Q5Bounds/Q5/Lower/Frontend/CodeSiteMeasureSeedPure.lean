import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase

/-! # Restricting the graph to the seed in the pure calculus

Use each pair already witnessing a trace entry as the witness to the
corresponding restricted entry. Thus no pairing axiom or uniqueness
argument for the selected pairs is needed here.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

open Measure (Pr take move ap specialize)
open Measure.Seed (entDepth ordDepth)

local macro "seed_cost" : tactic =>
  `(tactic| (simp only [price, Measure.R, total, injective, fromIndex, row, imageLaw,
    restrictionLaw, subset, both, preserves, bijective, Superhuge.mapOn, functional,
    entDepth, ordDepth, depth_rename, depth_ex, depth_and, depth] <;> decide +kernel))

structure Facts (Γ : List (HF.Formula n)) (J l u s j : Fin n) : Prop where
  fn : Pr Γ (functional J) 0
  inj : Pr Γ (injective J) 0
  ord : Pr Γ (preserves J) 0
  all : Pr Γ (total J l u) 0
  im : Pr Γ (imageLaw s J l u) 0
  rest : Pr Γ (restrictionLaw j J l s) 0

namespace Facts

theorem map (h : Facts Γ J l u s j) (e : Force.extend f Γ Δ) :
    Facts Δ (f J) (f l) (f u) (f s) (f j) :=
  ⟨move e h.fn,move e h.inj,move e h.ord,move e h.all,move e h.im,move e h.rest⟩

private theorem imageAt (h : Facts Γ J l u s j) (y : Fin n) :
    Pr Γ (both (.mem y s) (andF (.mem y u) (fromIndex J l y))) 2 :=
  specialize h.im y (by seed_cost)

private theorem restAt (h : Facts Γ J l u s j) (z : Fin n) :
    Pr Γ (both (.mem z j) (andF (.mem z J) (row l s z))) 2 :=
  specialize h.rest z (by seed_cost)

theorem bound (h : Facts Γ J l u s j) : Pr Γ (subset s u) 60 := by
  let a := HF.Formula.mem 0 s.succ
  have b := (h.map (Order.added a Γ)).imageAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.left (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

theorem sub (h : Facts Γ J l u s j) : Pr Γ (subset j J) 60 := by
  let a := HF.Formula.mem 0 j.succ
  have b := (h.map (Order.added a Γ)).restAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.left (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem noStrays (h : Facts Γ J l u s j) :
    Pr Γ (.all (.imp (.mem 0 j.succ) (row l.succ s.succ 0))) 60 := by
  let a := HF.Formula.mem 0 j.succ
  have b := (h.map (Order.added a Γ)).restAt 0
  have p : Pr (a :: Γ.map (rename Fin.succ)) a 0 := take List.mem_cons_self
  have c := ap (b.left (by seed_cost)) p
  exact (c.right (by seed_cost)).impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem rowIntro (il : Pr Γ (.mem i l) 24) (ys : Pr Γ (.mem y s) 100)
    (ord : Pr Γ (VonNeumannArithmetic.ordered i y z) 24) : Pr Γ (row l s z) 172 := by
  have inner := il.andI (ys.andI ord (by seed_cost)) (by seed_cost)
  have val : Pr Γ (ex (andF (.mem i.succ l.succ)
      (andF (.mem 0 s.succ) (VonNeumannArithmetic.ordered i.succ 0 z.succ)))) 160 :=
    Deriv.exI y inner (by seed_cost)
  exact Deriv.exI i val (by seed_cost)

private theorem keep (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 24)
    (ys : Pr Γ (.mem y s) 100) (old : Pr Γ (entry J i y) 24) :
    Pr Γ (entry j i y) 300 := by
  let A := andF (VonNeumannArithmetic.ordered i.succ y.succ 0) (.mem 0 J.succ)
  have e := Order.added A Γ
  have pair : Pr (A :: Γ.map (rename Fin.succ)) A 0 := take List.mem_cons_self
  have o := pair.left (by seed_cost)
  have r := rowIntro (i:=i.succ) (y:=y.succ) (l:=l.succ) (s:=s.succ) (z:=0)
    (move e il) (move e ys) o
  have test := (pair.right (by seed_cost)).andI r (by seed_cost)
  have mem := ap (((h.map e).restAt 0).right (by seed_cost)) test
  have result := (o.andI mem (by seed_cost)).exFresh (by seed_cost)
  exact Measure.pad (old.exE (q:=entry j i y) result (by seed_cost) (by seed_cost)) (by decide)

private theorem hit (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 24)
    (yu : Pr Γ (.mem y u) 24) (old : Pr Γ (entry J i y) 24) :
    Pr Γ (.mem y s) 100 := by
  have fromI : Pr Γ (fromIndex J l y) 60 :=
    Deriv.exI i (il.andI old (by seed_cost)) (by seed_cost)
  have b := (h.imageAt y).right (by seed_cost)
  exact Measure.pad (ap b (yu.andI fromI (by seed_cost))) (by decide)

private theorem totalNew (h : Facts Γ J l u s j) : Pr Γ (total j l s) 400 := by
  let a := HF.Formula.mem 0 l.succ
  let Ψ := a :: Γ.map (rename Fin.succ)
  let P := andF (.mem 0 u.succ.succ) (entry J.succ.succ 1 0)
  have il : Pr Ψ a 24 := take List.mem_cons_self
  have c := h.map (Order.added a Γ)
  have val : Pr Ψ (ex P) 25 := ap (specialize c.all 0 (by seed_cost)) il
  have e := Order.added P Ψ
  have b := c.map e
  have found : Pr (P :: Ψ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have old := found.right (by seed_cost)
  have ys := b.hit (i:=1) (y:=0) (move e il) (found.left (by seed_cost)) old
  have kept := b.keep (i:=1) (y:=0) (move e il) ys old
  have ans : Pr (P :: Ψ.map (rename Fin.succ))
      (andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0)) 324 :=
    ys.andI kept (by seed_cost)
  have done : Pr Ψ (ex (andF (.mem 0 s.succ.succ) (entry j.succ.succ 1 0))) 384 :=
    val.exE (ans.exFresh (by seed_cost)) (by unfold P; seed_cost) (by seed_cost)
  exact done.impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem onto (h : Facts Γ J l u s j) :
    Pr Γ (.all (.imp (.mem 0 s.succ) (fromIndex j.succ l.succ 0))) 400 := by
  let a := HF.Formula.mem 0 s.succ
  let Ψ := a :: Γ.map (rename Fin.succ)
  let P := andF (.mem 0 l.succ.succ) (entry J.succ.succ 0 1)
  have ys : Pr Ψ a 0 := take List.mem_cons_self
  have c := h.map (Order.added a Γ)
  have data := ap ((c.imageAt 0).left (by seed_cost)) ys
  have src : Pr Ψ (ex P) 51 := data.right (by seed_cost)
  have e := Order.added P Ψ
  have found : Pr (P :: Ψ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have il := found.left (by seed_cost)
  have kept := (c.map e).keep (i:=0) (y:=1) il
    (Measure.pad (move e ys) (by decide)) (found.right (by seed_cost))
  have ans : Pr (P :: Ψ.map (rename Fin.succ))
      (andF (.mem 0 l.succ.succ) (entry j.succ.succ 0 1)) 324 :=
    il.andI kept (by seed_cost)
  have done : Pr Ψ (fromIndex j.succ l.succ 0) 384 :=
    src.exE (ans.exFresh (by seed_cost)) (by unfold P; seed_cost) (by seed_cost)
  exact done.impI.allI.enlarge (by unfold a; seed_cost) (by decide)

private theorem liftEntry (h : Facts Γ J l u s j) (r : Pr Γ (entry j x y) 0) :
    Pr Γ (entry J x y) 160 := by
  let A := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 j.succ)
  have t : Pr (A :: Γ.map (rename Fin.succ)) A 0 := take List.mem_cons_self
  have b := (h.map (Order.added A Γ)).restAt 0
  have z := ap (b.left (by seed_cost)) (t.right (by seed_cost))
  have ent := (t.left (by seed_cost)).andI (z.left (by seed_cost)) (by seed_cost)
  exact Measure.pad (r.exE (q:=entry J x y) (ent.exFresh (by seed_cost))
    (by seed_cost) (by seed_cost)) (by decide)

private theorem twoRows {a b : Fin n} {P : HF.Formula n} (h : Facts Γ J l u s j)
    (rule : Pr Γ (.imp (entry J x y) (.imp (entry J a b) P)) 8)
    (size : depth P ≤ 1024) : Pr Γ (.imp (entry j x y) (.imp (entry j a b) P)) 166 := by
  let r := entry j x y
  let t := entry j a b
  have m := comp (Force.addContext Γ r) (Force.addContext (r :: Γ) t)
  have c := h.map m
  have p : Pr (t :: r :: Γ) r 0 := take (.tail _ List.mem_cons_self)
  have q : Pr (t :: r :: Γ) t 0 := take List.mem_cons_self
  have f := rule.weaken (Θ:=t :: r :: Γ) (fun _ h => .tail _ (.tail _ h))
  have z := ap (ap f (c.liftEntry (x:=x) (y:=y) p)) (c.liftEntry (x:=a) (y:=b) q)
  exact z.impI.impI.enlarge (by
    simp only [r,t,price,Measure.R,entDepth,depth]
    omega) (by decide)

private theorem fresh (h : Facts Γ J l u s j) :
    Facts (Γ.map (rename Fin.succ)) J.succ l.succ u.succ s.succ j.succ :=
  h.map (f:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

private theorem fnNew (h : Facts Γ J l u s j) : Pr Γ (functional j) 180 := by
  have a := h.fresh.fresh.fresh
  have rule := specialize (specialize (specialize a.fn 2 (by seed_cost))
    1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=2) (y:=1) (a:=2) (b:=0) (P:=.eq 1 0)
    (Measure.pad rule (by decide)) (by seed_cost)
  exact f.allI.allI.allI.enlarge (by seed_cost) (by decide)

private theorem injNew (h : Facts Γ J l u s j) : Pr Γ (injective j) 180 := by
  have a := h.fresh.fresh.fresh
  have rule := specialize (specialize (specialize a.inj 2 (by seed_cost))
    1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=2) (y:=0) (a:=1) (b:=0) (P:=.eq 2 1)
    (Measure.pad rule (by decide)) (by seed_cost)
  exact f.allI.allI.allI.enlarge (by seed_cost) (by decide)

theorem ordNew (h : Facts Γ J l u s j) : Pr Γ (preserves j) 190 := by
  have a := h.fresh.fresh.fresh.fresh
  have rule := specialize (specialize (specialize (specialize a.ord 3
    (by seed_cost)) 2 (by seed_cost)) 1 (by seed_cost)) 0 (by seed_cost)
  have f := a.twoRows (x:=3) (y:=1) (a:=2) (b:=0) (P:=both (.mem 3 2) (.mem 1 0))
    rule (by seed_cost)
  exact f.allI.allI.allI.allI.enlarge (by seed_cost) (by decide)

theorem bijNew (h : Facts Γ J l u s j) : Pr Γ (bijective j l s) 472 := by
  have m := h.fnNew.andI (h.totalNew.andI h.noStrays (by seed_cost)) (by seed_cost)
  exact m.andI (h.onto.andI h.injNew (by seed_cost)) (by seed_cost)

/-- If J sends i to l on the old domain, the increasing enumeration
of the seed takes i to its own domain l. -/
theorem pointed (h : Facts Γ J l u s j) (il : Pr Γ (.mem i l) 0)
    (lu : Pr Γ (.mem l u) 0) (old : Pr Γ (entry J i l) 0) :
    Pr Γ (Two.orderType s i) 544 := by
  have lmem := h.hit (Measure.pad il (by decide)) (Measure.pad lu (by decide))
    (Measure.pad old (by decide))
  have ent := h.keep (Measure.pad il (by decide)) lmem (Measure.pad old (by decide))
  have inner : Pr Γ (ex (andF (bijective 0 l.succ s.succ)
      (andF (preserves 0) (entry 0 i.succ l.succ)))) 508 :=
    Deriv.exI j (h.bijNew.andI (h.ordNew.andI ent (by seed_cost)) (by seed_cost)) (by seed_cost)
  unfold Two.orderType
  exact Deriv.exI l (lmem.andI inner (by seed_cost)) (by
    unfold Two.increasing
    seed_cost)

end Facts
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
