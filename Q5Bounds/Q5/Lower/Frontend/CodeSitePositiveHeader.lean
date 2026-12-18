import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRequest

/-! # Exposing the two nested pair graphs of a decoded proof header

To pass the cursor p to the continuation, recover its number guard from
the graph of the inner pair. The decoder's witnesses z and u retain their
own number guards. Only these three numbers and two pair equations pass
through the handoff, so the goal can have the full scan depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

namespace ParseHead

def encoded (z a u r : Fin n) :=
  ex (andF (.eq 0 r.succ) (ex (ex (andF (Pairs.inside z.succ.succ.succ a.succ.succ.succ 1)
    (andF (.eq 0 u.succ.succ.succ) (pairF 1 0 2))))))

def tree (z a u r : Fin n) :=
  guard (andF (pairF z.succ a.succ 0) (pairF 0 u.succ r.succ))

theorem treeSize (z a u r : Fin n) : depth (tree z a u r) ≤ 800 := by
  rw [tree,DecoderArithmetic.Path.guard,depth_ex,depth_and,depth_and,
    DecoderLookup.numberDepth,Row.MP.Tag.size,Row.MP.Tag.size]
  decide

theorem treeMap (f : Fin n → Fin m) :
    rename f (tree z a u r) = tree (f z) (f a) (f u) (f r) := by
  rw [tree,DecoderArithmetic.Path.guard,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_pair,Line.rename_pair]
  rfl

open Row.MP.Witness.Reach.Pure (openTwo pairChange)
open private Row.Rejection.Trail.Pairs.term from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailPairs
open DecoderArithmetic (Build)
open DecoderArithmetic.Values (carry fit)
open AddSeed (Pf get pad extra)

private theorem inner (A : Base Γ) (g : Pf Γ (Pairs.inside z a p) 24)
    (outer : Pf Γ (pairF p u r) 5048) : Pf Γ (tree z a u r) 12000 := by
  have E := A.facts.data.basis.env
  have h₁ := Row.Rejection.Trail.Pairs.term A (pad g (by decide)) (pad (E.refl p) (by decide))
  let P := pairF z a p
  have n := Row.MP.Witness.Reach.Grow.outputGuard (x:=z) (y:=a) (z:=p)
    (Γ:=P :: Γ) (get List.mem_cons_self)
  have u : Build (P :: Γ) (tree z a u r) AddSeed.K 5108 := by
    apply Build.one (d:=5096) p
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_pair,Line.rename_pair]
    exact (DecoderArithmetic.done n).and ((DecoderArithmetic.done
      (show Pf (P :: Γ) P 0 from get List.mem_cons_self)).and (DecoderArithmetic.done (extra P outer)))
  exact pad ((u (fit ((treeSize ..).trans (by decide)))).inlineProof h₁) (by decide)

theorem read (A : Base Γ) (h : Pf Γ (encoded z a u r) 0) :
    Pf Γ (tree z a u r) 13000 := by
  have sz : depth (encoded z a u r) ≤ 2000 := by
    simp only [encoded,Pairs.inside,depth_ex,depth_and,Row.MP.Tag.size,depth]
    decide
  unfold encoded at h sz
  refine pad (Row.Rejection.Probe.read (T:=tree z a u r) (e:=12500) h sz
    ((treeSize ..).trans (by decide)) ?_) (by decide)
  intro Δ l eq q
  rw [treeMap]
  rw [depth_ex,depth_and] at sz
  refine pad (openTwo (T:=tree z.succ a.succ u.succ r.succ) (e:=12000) q (by omega)
    ((treeSize ..).trans (by decide)) ?_) (by decide)
  intro Ξ j left right outer
  have B := A.map (Force.comp l j)
  have e : Pf Ξ (.eq 2 r.succ.succ.succ) 24 := carry j eq
  have m := pairChange (x:=1) (y:=0) (z:=2) (i:=1) (j:=u.succ.succ.succ)
    (w:=r.succ.succ.succ) B (pad (B.facts.data.basis.env.refl 1) (by decide))
    right (pad e (by decide)) outer
  rw [treeMap]
  exact inner B left m

end ParseHead

open Strong (Pf K pad get carry extra fit)
open ParseHead (tree encoded treeSize)

private theorem splitHeader (A : Base Γ) (h : Pf Γ (encoded z a u r) 0)
    (sm : price Q+64 ≤ Strong.K)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ p, Pf Δ (number p) 0 → Pf Δ (pairF (l z) (l a) p) 0 →
      Pf Δ (pairF p (l u) (l r)) 0 → Pf Δ (rename l Q) d) : Pf Γ Q (d+15000) := by
  let W := encoded z a u r
  have g := ParseHead.read (z:=z) (a:=a) (u:=u) (r:=r)
    (A.map (Force.addContext Γ W)) (AddSeed.get List.mem_cons_self)
  have w := (g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof h
  let T := tree z a u r
  let j := Force.addContext Γ T
  have b := treeSize z a u r
  have q : Pf (T :: Γ) Q (d+48+96) := by
    refine Native.take (d:=d+48) (get List.mem_cons_self) b sm ?_
    intro Δ e nt p
    refine Native.fields p (Native.inside b) ?_
    intro Ξ c f s
    have u := Strong.carry c nt
    rw [Line.rename_number] at u
    exact go (Force.comp j (Force.comp e c)) 0 u f s
  exact pad (q.inlineProof w) (by omega)

theorem withHeader (A : Base Γ) (h : Pf Γ (pairAt head r a) 144) (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ z p u, Pf Δ (number z) 0 → Pf Δ (number p) 0 → Pf Δ (number u) 0 →
      Pf Δ (pairF z (l a) p) 0 → Pf Δ (pairF p u (l r)) 0 → Pf Δ (rename l Q) d) :
    Pf Γ Q (d+2^226) := by
  let Y := encoded 1 a.succ.succ 0 r.succ.succ
  let H := guard (guard Y)
  have b : depth H ≤ 800 := by
    simp only [H,Y,DecoderArithmetic.Path.guard,encoded,Pairs.inside,depth_ex,depth_and,
      Row.MP.Tag.size,DecoderLookup.numberDepth,depth]
    decide
  have size : price Q+64 ≤ Strong.K := by unfold price Strong.K; omega
  have body : Pf (H :: Γ) Q (d+15000+96+96) := by
    refine Native.take (d:=d+15000+96) (get List.mem_cons_self) b size ?_
    intro Δ e nz h₁
    refine Native.take (d:=d+15000) h₁ (Native.inside b) (Native.lifted size) ?_
    intro Ξ j nu h₂
    let l := Force.comp (Force.addContext Γ H) (Force.comp e j)
    refine splitHeader (z:=1) (u:=0) (r:=r.succ.succ) (a:=a.succ.succ) (A.map l)
      h₂ (Native.lifted (Native.lifted size)) ?_
    intro k Λ g i p np left right
    have zz := Row.MP.numMap (Force.comp j i) nz
    have uu := Row.MP.numMap i nu
    rw [Line.rename_comp,Line.rename_comp]
    have body := go (Force.comp l i) (g 1) p (g 0) zz np uu left right
    exact body
  exact pad (body.inlineProof h) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
