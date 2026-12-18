import Q5Bounds.Q5.Lower.Reserve
import Q5Bounds.Compiler.Declarations

/-!
# Allocating a decoder with a spare row

After the child's budget the parent reserves eight points
`b, c₀, d₀, t, t', c, d, B`. A critical orbit through b and c₀
is adjusted above the working prefix. In the image grid the second
orbit moves row r+2 past every second image of a lower row.
-/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0
open ScopeSupportFibres (Position move)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveLive (high)

variable {A : BinaryFamily} {m V d r : Nat} {s w : Base m V}

structure Decoder (A : BinaryFamily) (r : Nat) (i : Fin (V+1))
    (s w : Base m V) (f g : Nat) : Prop where
  drop : w.budget < s.budget
  rows : Rows A [g,f] s w V
  crit : signature m f = (s.coords i).val
  above : s.head < move A m f (s.coords i)
  low : Rows A [f] s w (r+1)
  highUpper : (w.coords (high V)).val ≤ signature m g
  spare : ∃ (j : Fin (V+1)) (b : Position m), j.val = r+2 ∧ b < w.coords j ∧
    ∀ k : Fin (V+1), k.val ≤ r+1 → move A m f (w.coords k) < b
  small : f < 2^m

private theorem firstOrbit {n : Nat} {z : Nat → Nat} (grid : Grid A m (n+8) z)
    {i : Nat} (hi : i ≤ n) :
    ∃ f, signature m f = z i ∧ act A m f (z i) = z (n+1) ∧
      act A m f (z (n+6)) < z (n+7) ∧
      (∀ k, k ≤ n → act A m f (z k) < z (n+2)) ∧ f < 2^m := by
  obtain ⟨a,crit,first,second,third⟩ := grid.four
    (show i < n+1 by omega) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)
  obtain ⟨h,sig,hc,hd,_⟩ := grid.four
    (show n+2 < n+6 by omega) (Nat.lt_succ_self _) (Nat.lt_succ_self _) le_rfl
  have fix {x} (p : x < z (n+2)) := fixes_below_signature A m h x (p.trans_eq sig.symm)
  have low {k} (hk : k ≤ n+1) : act A m h (z k) = z k :=
    fix (grid.strict (by omega) (by omega))
  refine ⟨(A m).mul h a, ?_, ?_, ?_, ?_, (A m).mul_lt ..⟩
  · rw [signature_mul,crit,low (by omega)]
  · have p := act_application A m h a (z i)
    rwa [low (by omega),first,low le_rfl] at p
  · have p := act_application A m h a (z (n+2))
    rw [hc,third] at p
    have smaller := act_strict_below_cap A m h (z (n+3)) (z (n+6))
      (grid.strict (by omega) (by omega)) (by rw [hd]; exact grid.live (by omega))
    rwa [p,← hd]
  · intro k hk
    have below : act A m a (z k) < z (n+2) := by
      have step := act_strict_below_cap A m a (z k) (z (n+1))
        (grid.strict (by omega) (by omega)) (by rw [second]; exact grid.live (by omega))
      rwa [second] at step
    have p := act_application A m h a (z k)
    rw [low (by omega),fix below] at p
    rwa [p]

theorem Reserve.decoder (funds : Reserve A (d+8) s) (i : Fin (V+1)) (wide : r+2 ≤ V) :
    ∃ w f g, Decoder A r i s w f g ∧ Reserve A d w := by
  obtain ⟨z,l⟩ := funds
  let n := last V d
  have grid : Grid A m (n+8) z := l.grid
  have hn : V ≤ n := by unfold n last; omega
  obtain ⟨f,crit,first,cap,low,small⟩ := firstOrbit grid (i := i.val) (by omega)
  let y := fun k => act A m f (z k)
  have upto : y (n+6) < z (n+8) :=
    cap.trans (grid.strict (Nat.lt_succ_self _) le_rfl)
  have img : Grid A m (n+6) y :=
    (grid.restrict (by omega)).map f (upto.trans grid.cap)
  let j : Fin (V+1) := ⟨r+2, by omega⟩
  have hj : j.val = r+2 := rfl
  obtain ⟨g,sig,hit,step,_⟩ := img.four (show j.val < n+4 by omega)
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) le_rfl
  have under : act A m g (y n) < y (n+5) := by
    have less := act_strict_below_cap A m g (y n) (y (n+4))
      (img.strict (by omega) (by omega)) (by rw [step]; exact img.live (by omega))
    rwa [step] at less
  have bound := (under.trans (img.strict (Nat.lt_succ_self _) le_rfl)).trans upto
  let run : Grid A m (last V d) (fun k => act A m g (y k)) :=
    (img.restrict (by unfold n; omega)).map g (bound.trans grid.cap)
  have fix (k : Fin (V+1)) (hk : k.val ≤ r+1) : act A m g (y k.val) = y k.val :=
    fixes_below_signature A m g _ (by rw [sig]; exact img.strict (by omega) (by omega))
  refine ⟨run.frame, f, g, ?_, run.reserve⟩
  refine ⟨?_, ?_, crit.trans (l.rows i).symm, ?_, ?_, ?_, ?_, small⟩
  · change act A m g (y n) < s.budget.val
    rw [l.budget]
    exact bound
  · intro k _
    exact Fin.ext (congrArg (fun x => act A m g (act A m f x)) (l.rows k).symm)
  · change s.head.val < act A m f (s.coords i).val
    rw [l.head, l.rows, first]
    exact grid.strict (by omega) (by omega)
  · intro k hk
    exact Fin.ext ((fix k hk).trans (congrArg (act A m f) (l.rows k).symm))
  · change act A m g (y (high V).val) ≤ signature m g
    have hu : (high V).val ≤ r+1 := by change min 1 V ≤ _; omega
    rw [fix _ hu,sig]
    exact img.mono (by omega) (by omega)
  · refine ⟨j,⟨y (n+2), Nat.lt_succ_of_lt (img.live (by omega))⟩,hj,?_,?_⟩
    · change y (n+2) < act A m g (y j.val)
      rw [hit]
      exact img.strict (by omega) (by omega)
    · intro k hk
      change act A m f (act A m g (y k.val)) < act A m f (z (n+2))
      rw [fix k hk]
      exact act_strict_below_cap A m f _ _ (low k.val (by omega)) (img.live (by omega))

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value Within env rename)
open MoveLive (classKey ClassHandle classKey_live formulaRank)
open MoveLiveNest (nested Strong Allocation nested_live)
open MoveEntryReserve (Image idle)

variable {F : Ctx}

/-- Use the actual reserved decoder as an outer declaration, retaining
its strong form for witness reflection. The evaluator's registration
route starts here, in the current world. -/
theorem Reserve.outerBirth (funds : Reserve A (d+8) s) (D : Desc F) (σ : Tuple m F)
    (wide : r+2 ≤ V) (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j)) :
    ∃ t f g, Reserve A d t ∧ Allocation A r idle (fun _ => True) s t (s.coords 0) f g ∧
      Strong A s.coords r t f ∧
      (∀ i, s.coords i < t.coords 0) ∧ t.coords 0 = move A m f (s.coords 0) ∧
      Within (t.coords 0) (nested (s.coords 0) s.coords D σ) ∧
      Eq (α := Tuple m F) ((env A m F).act [g,f] σ) ((env A m F).act [f] σ) := by
  obtain ⟨t,f,g,h,run⟩ := funds.decoder 0 wide
  have key : Strong A s.coords r t f := ⟨h.crit,h.low,h.spare⟩
  have front := key.row 0 (Nat.zero_le _)
  have fit (i) : s.coords i < t.coords 0 := by
    rw [front]
    exact (s.rows i).trans_lt h.above
  have upper : (t.coords 0).val ≤ signature m g :=
    Nat.le_trans (t.ordered.monotone (Fin.zero_le (high V))) h.highUpper
  have positive : 0 < f := by
    have bound : signature m f < m :=
      h.crit.trans_lt (Nat.lt_of_le_of_lt ((s.rows 0).trans s.bounded) s.inside)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,signature_zero] at bound
    exact (Nat.lt_irrefl _ bound)
  obtain ⟨term,_,eval⟩ := positiveKey positive
  have alloc : Allocation A r idle (fun _ => True) s t (s.coords 0) f g := by
    refine ⟨h.drop,h.rows,key.handle le_rfl,h.above,front.ge,upper,h.highUpper,
      h.spare,t,[],Image.id t,t.bounded,trivial,⟨_,rfl⟩,term,?_⟩
    simp only [MoveEntryPort.routed, MovePullReplay.word,List.map_cons,List.map_nil,
      MoveGuardedInherited.Resume.routed, MoveStoredBody.keyName_eval,eval,Nat.mod_eq_of_lt h.small,
      MoveReserve.rebase,List.foldr_nil]
  exact ⟨t,f,g,run,alloc,key,fit,front,nested_live (fit 0) fit caps,
    alloc.agreeHigh (X := env A m F) (x := σ) caps⟩

/-- Class declarations pivot at row one. The old raw frontier stays
fixed and all captured parameters are available with their old names. -/
theorem Reserve.classBirth (funds : Reserve A (d+8) s) (D : Desc F) (σ : Tuple m F)
    (wide : formulaRank D + 2 ≤ V)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j)) :
    ∃ (w : Base m V) (a : Nat), w.budget < s.budget ∧ Reserve A d w ∧
      ClassHandle A s.coords (formulaRank D) w a ∧
      Within (w.coords (high V)) (classKey s.coords D σ) ∧ w.coords 0 = s.coords 0 ∧
      ∃ fs, Rows A fs s w V ∧ ∀ {i : Kind} (y : Value m i),
        Within (s.coords (high V)) y → rename A fs y = y := by
  obtain ⟨w,f,g,h,run⟩ := funds.decoder (high V) wide
  have gap : s.coords 0 < s.coords (high V) := s.ordered (Fin.lt_def.mpr
    (by change 0 < min 1 V; omega))
  have highLe : (high V).val ≤ formulaRank D + 1 := by change min 1 V ≤ _; omega
  have raw : w.coords 0 = s.coords 0 := (h.low 0 (Nat.zero_le _)).trans
    (Fin.ext (fixes_below_signature A m f _ (Nat.lt_of_lt_of_eq gap h.crit.symm)))
  have front : w.coords (high V) = move A m f (s.coords (high V)) := h.low _ highLe
  have key : ClassHandle A s.coords (formulaRank D) w f := by
    obtain ⟨j,b,hj,hb,room⟩ := h.spare
    exact ⟨⟨h.crit,raw,gap,h.low⟩,j,hj,(room _ highLe).trans hb⟩
  have under (i) : s.coords i < w.coords (high V) := by
    rw [front]
    exact (s.rows i).trans_lt h.above
  refine ⟨w,f,h.drop,run,key,
    (fun {_} j => (classKey_live (D := D) (σ := σ)).mpr ⟨under,caps⟩ j),raw,[g,f],h.rows,?_⟩
  intro i y live
  have fixed := live.fix (A := A) f h.crit.ge
  have fixed' := live.fix (A := A) g (Nat.le_trans (under (high V)).le h.highUpper)
  rw [show [g,f] = [g] ++ [f] from rfl,MoveEntryOwner.rename_append,fixed,fixed']

end Q5Bounds.Q5.Lower
