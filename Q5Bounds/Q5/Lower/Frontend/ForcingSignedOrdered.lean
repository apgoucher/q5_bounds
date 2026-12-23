import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBox

/-! # Relativization of an ordered pair in a closed room -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (closedF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
variable {x y z w : Fin n}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {s t : Fin n}

def parts (x y z s t : Fin n) :=
  andF (doubleton x x s) (andF (doubleton x y t) (doubleton s t z))

def partsAt (U x y z s t : Fin n) :=
  andF (smallPair U x x s) (andF (smallPair U x y t) (smallPair U s t z))

private theorem inside (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mz : Pf Γ (.mem z U) h) (ms : Pf Γ (.mem s U) h) (mt : Pf Γ (.mem t U) h) :
    Reading Γ (parts x y z s t) (partsAt U x y z s t) 64 (h+200) := by
  have l := doubleRead b mx mx ms
  have m := doubleRead b mx my mt
  have r := doubleRead b ms mt mz
  have v := combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) m.read r.read
  have w := combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) m.write r.write
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,?_,?_⟩
  · exact combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Force.pad l.read (by omega)) v
  · exact combine (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (Force.pad l.write (by omega)) w

set_option maxHeartbeats 840000 in
theorem ordRead (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mz : Pf Γ (.mem z U) h) :
    Reading Γ (ordered x y z) (rel (ordered x y z) U id) 64 (h+360) := by
  let A := parts x.succ.succ y.succ.succ z.succ.succ 1 0
  let B := partsAt U.succ.succ x.succ.succ y.succ.succ z.succ.succ 1 0
  let L := ex (ex A)
  let D := askAt U.succ B
  let R := askAt U D
  change Reading Γ L R 64 (h+360)
  have sa : depth A ≤ 48 := of_decide_eq_true rfl
  have sb : depth B ≤ 48 := of_decide_eq_true rfl
  have sl : depth L ≤ 64 := by simp only [L,depth_ex]; omega
  have sr : depth R ≤ 64 := by simp only [R,D,askAt,depth]; omega
  refine ⟨sl,sr,?_,?_⟩
  · let Λ := ex A :: (L :: Γ).map (rename Fin.succ)
    let Ξ := A :: Λ.map (rename Fin.succ)
    have i := Force.comp (added (ex A) (L :: Γ)) (added A Λ)
    have g := (b.push L).map i
    have l : Pf Ξ A 0 := get List.mem_cons_self
    have last := (l.right (of_decide_eq_true rfl)).right (of_decide_eq_true rfl)
    have c : Pf Ξ (.mem z.succ.succ U.succ.succ) h := carry i (extra L mz)
    have pay := b.paid
    have ms := g.below (y:=1) c (Force.pad (g.eqs.leftMem last) (by omega))
    have mt := g.below (y:=0) c (Force.pad (g.eqs.rightMem last) (by omega))
    have q := inside (h:=h+30) (x:=x.succ.succ) (y:=y.succ.succ) (g.grow (by omega))
      (Force.pad (carry i (extra L mx)) (by omega)) (Force.pad (carry i (extra L my)) (by omega))
      (Force.pad c (by omega)) ms mt
    have t : Pf Ξ B (h+231) := Force.pad (Force.ap q.read l) (by omega)
    have v := freshAt (U:=U.succ) mt t (of_decide_eq_true rfl)
    have r : Pf Λ (ex A) 0 := get List.mem_cons_self
    have one : (1 : Fin (n+2)) = (0 : Fin (n+1)).succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (by omega : 1 < n+2)
    rw [one] at ms
    have guard : Pf Ξ (rename (Fin.succ : Fin (n+1) → Fin (n+2)) (.mem 0 U.succ)) (h+30) := by
      rw [rename]
      exact ms
    have s := r.exE (q:=.mem 0 U.succ) (e:=h+30) guard
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have d := r.exE (q:=D) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have u := freshAt (U:=U) s d (of_decide_eq_true rfl)
    have f : Pf (L :: Γ) L 0 := get List.mem_cons_self
    exact (f.exE (q:=R) u (of_decide_eq_true rfl) (of_decide_eq_true rfl)).impI.enlarge
      (of_decide_eq_true rfl) (by omega)
  · let Λ := D :: .mem 0 U.succ :: (R :: Γ).map (rename Fin.succ)
    let Ξ := B :: .mem 0 U.succ.succ :: Λ.map (rename Fin.succ)
    have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
      intro p h
      rw [← Line.rename_comp]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ (.tail _
        (List.mem_map_of_mem (.tail _ h))))))
    have ms : Pf Ξ (.mem 1 U.succ.succ) h := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    have mt : Pf Ξ (.mem 0 U.succ.succ) h := get (.tail _ List.mem_cons_self)
    have q := inside (x:=x.succ.succ) (y:=y.succ.succ) (z:=z.succ.succ)
      (b.map i) (carry i mx) (carry i my) (carry i mz) ms mt
    have t : Pf Ξ A (h+201) := Force.pad (Force.ap q.write (get (d:=0) List.mem_cons_self)) (by omega)
    have f : Pf Λ D 0 := get List.mem_cons_self
    have g := openAt (v:=ex A) f (t.exFresh (by rw [price,depth_ex]; unfold K; omega))
      (by omega) (by rw [depth_ex]; omega)
    have l : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have t := openAt (v:=L) l (g.exFresh (by change price L ≤ K; unfold price K; omega))
      (by simp only [D,askAt,depth]; omega) (by omega)
    apply t.impI.enlarge _ (by omega)
    simp only [price,K,depth]; omega

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
