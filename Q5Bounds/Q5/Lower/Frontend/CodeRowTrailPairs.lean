import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong

/-! # Reading native pair and tree tests in a marked row

Opening the computed pair exposes equality witnesses for each argument.
Substitute those equalities into its pair graph. At the intermediate
node of a tree the graph itself supplies the missing number guard.
Only this small existential package crosses from arithmetic reasoning
to the continuation, whose target can have the full row price.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open private Line.rename_ex Line.rename_and Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {h k v i x y z t a r : Fin n}

namespace Pairs
open AddSeed (Pf pad get extra)
open DecoderArithmetic (Build)
open DecoderArithmetic.Values (carry fit)
open DecoderArithmetic.Path (guard)

def inside (x y z : Fin n) :=
  ex (ex (andF (.eq 1 x.succ.succ) (andF (.eq 0 y.succ.succ) (pairF 1 0 z.succ.succ))))

def outside (h k v r : Fin n) :=
  ex (ex (andF (.eq 1 h.succ.succ)
    (andF (inside k.succ.succ v.succ.succ 0) (pairF 1 0 r.succ.succ))))

def tree (i h k v : Fin n) :=
  guard (andF (pairF k.succ v.succ 0) (pairF h.succ 0 i.succ))

theorem treeMap (f : Fin n → Fin m) (i h k v : Fin n) :
    rename f (tree i h k v) = tree (f i) (f h) (f k) (f v) := by
  rw [tree,DecoderArithmetic.Path.guard,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_pair,Line.rename_pair]
  rfl

theorem size (i h k v : Fin n) : depth (tree i h k v) ≤ 800 := by
  rw [tree,DecoderArithmetic.Path.guard,depth_ex,depth_and,depth_and,
    DecoderLookup.numberDepth,DecoderArithmetic.Commutative.pairDepth,DecoderArithmetic.Commutative.pairDepth]
  decide

private theorem term (A : Base Γ) (g : Pf Γ (inside x y r) 48)
    (e : Pf Γ (.eq r z) 24) : Pf Γ (pairF x y z) 6000 := by
  have sm : depth (inside x y r) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold inside at g sm
  refine pad (openTwo (T:=pairF x y z) (e:=5048) g sm
    (by rw [DecoderArithmetic.Commutative.pairDepth];decide) ?_) (by decide)
  intro Δ j a b p
  rw [Line.rename_pair]
  have eq : Pf Δ (.eq r.succ.succ z.succ.succ) 24 := carry j e
  exact pairChange (A.map j) (pad a (by decide)) b (pad eq (by decide)) p

theorem readPair (A : Base Γ) (g : Pf Γ (Native.pair v x y) 0) :
    Pf Γ (pairF x y v) 6048 := by
  change Pf Γ (ex (andF (.eq 0 v.succ) (inside x.succ y.succ 0))) 0 at g
  have sm : depth (ex (andF (.eq 0 v.succ) (inside x.succ y.succ 0))) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  refine Probe.read (T:=pairF x y v) (e:=6000) g sm
    (by rw [DecoderArithmetic.Commutative.pairDepth];decide) ?_
  intro Δ j a b
  rw [Line.rename_pair]
  exact term (A.map j) (pad b (by decide)) a

private theorem inner (A : Base Γ) (g : Pf Γ (inside k v t) 48)
    (f : Pf Γ (pairF h t i) 5024) : Pf Γ (tree i h k v) 12000 := by
  have E := A.facts.data.basis.env
  have h₁ := term A g (pad (E.refl t) (by decide))
  let P := pairF k v t
  have n := MP.Witness.Reach.Grow.outputGuard (x:=k) (y:=v) (z:=t)
    (Γ:=P :: Γ) (get List.mem_cons_self)
  have u : Build (P :: Γ) (tree i h k v) AddSeed.K 5084 := by
    apply Build.one (d:=5072) t
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_pair,Line.rename_pair]
    exact (DecoderArithmetic.done n).and ((DecoderArithmetic.done
      (show Pf (P :: Γ) P 0 from get List.mem_cons_self)).and (DecoderArithmetic.done (extra P f)))
  exact pad ((u (fit ((size ..).trans (by decide)))).inlineProof h₁) (by decide)

private theorem outer (A : Base Γ) (g : Pf Γ (outside h k v r) 24)
    (e : Pf Γ (.eq r i) 24) : Pf Γ (tree i h k v) 12500 := by
  have sm : depth (outside h k v r) ≤ 2000 := by
    simp only [outside,inside,depth_ex,depth_and,DecoderArithmetic.Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold outside at g sm
  refine pad (openTwo (T:=tree i h k v) (e:=12000) g sm
    ((size ..).trans (by decide)) ?_) (by decide)
  intro Δ j a b p
  rw [treeMap]
  have eq : Pf Δ (.eq r.succ.succ i.succ.succ) 24 := carry j e
  have B := A.map j
  have f := pairChange B a (pad (B.facts.data.basis.env.refl 0) (by decide)) eq p
  exact inner B b f

theorem readTree (A : Base Γ) (g : Pf Γ (Recognize.shape i h k v) 0) :
    Pf Γ (tree i h k v) 12548 := by
  have sm : depth (ex (andF (.eq 0 i.succ) (outside h.succ k.succ v.succ 0))) ≤ 2000 :=
    (Recognize.shapeDepth i h k v).trans (by decide)
  refine Probe.read (T:=tree i h k v) (e:=12500) g sm ((size ..).trans (by decide)) ?_
  intro Δ j a b
  rw [treeMap]
  exact outer (A.map j) b a

end Pairs

open Strong (Pf pad get)

theorem nativePair (A : Base Γ) (p : Pf Γ (Native.pair v x y) 0) :
    Pf Γ (pairF x y v) (2^226) := by
  let R := Native.pair v x y
  have g := Pairs.readPair (v:=v) (x:=x) (y:=y) (A.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have z := g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (z.inlineProof p) (by decide)

theorem nativeTree (A : Base Γ) (p : Pf Γ (Recognize.shape i h k v) 0)
    (size : price Q + 64 ≤ Strong.K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ t, Pf Δ (number t) 0 → Pf Δ (pairF (f k) (f v) t) 0 →
        Pf Δ (pairF (f h) t (f i)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^226) := by
  let R := Recognize.shape i h k v
  have g := Pairs.readTree (i:=i) (h:=h) (k:=k) (v:=v) (A.map (Force.addContext Γ R))
    (AddSeed.get List.mem_cons_self)
  have w := (g.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p
  let T := Pairs.tree i h k v
  let j := Force.addContext Γ T
  have b := Pairs.size i h k v
  have a : Pf (T :: Γ) Q (d+48+96) := by
    refine Native.take (d:=d+48) (get List.mem_cons_self) b size ?_
    intro Δ e nt h
    refine Native.fields h (Native.inside b) ?_
    intro Ξ c f s
    have u := Strong.carry c nt
    rw [Line.rename_number] at u
    exact body (Force.comp j (Force.comp e c)) 0 u f s
  exact pad (a.inlineProof w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end

