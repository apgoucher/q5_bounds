import Q5Bounds.Q5.Lower.Frontend.CodeSetForce
import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureBase

/-! # Bounded ordinary deductions for the two measure tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {u k l b a g : Fin n} {p q : HF.Formula n} {f : Fin n → Fin m}

def Ready (Γ : List (HF.Formula n)) (u k l : Fin n) : Prop :=
  ∀ z ∈ inputs u k l, z ∈ Γ

theorem Ready.map (s : Ready Γ u k l) (i : Force.extend f Γ Δ) :
    Ready Δ (f u) (f k) (f l) := by
  intro z h
  rw [← inputs_map] at h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact i _ (s t ht)

theorem take {d : Nat} (h : p ∈ Γ) : Pr Γ p d :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) (Nat.zero_le _)

theorem pad (h : Pr Γ p d) (le : d ≤ e) : Pr Γ p e :=
  h.enlarge le_rfl le

theorem ap (h : Pr Γ (.imp p q) d) (a : Pr Γ p e) : Pr Γ q (max d e+1) :=
  (h.mp a).enlarge (max_le le_rfl le_rfl) le_rfl

theorem move (i : Force.extend f Γ Δ) (h : Pr Γ p d) : Pr Δ (rename f p) d := by
  apply (h.subst f).weaken
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  exact i _ hy

theorem room (h : depth p ≤ 1024) : price p + 64 ≤ R := by
  unfold price R
  omega

theorem cost (h : depth p ≤ 1024) : price p ≤ R :=
  (Nat.le_add_right _ 64).trans (room h)

theorem specialize {v : HF.Formula (n+1)} (h : Pr Γ (.all v) d) (x : Fin n)
    (sm : depth (.all v) ≤ 1024) : Pr Γ (rename (atSlot x) v) (d+2) :=
  (h.allE x).enlarge (max_le le_rfl (cost sm)) le_rfl

theorem askI {v : HF.Formula (n+1)} (t : Fin n)
    (live : Pr Γ (.mem t u) d) (yes : Pr Γ (rename (atSlot t) v) e)
    (sm : depth (ask u v) ≤ 1024) : Pr Γ (ask u v) (max d e+6) := by
  let bad := HF.Formula.all (.imp (.mem 0 u.succ) (.imp v .bot))
  have z : Pr (bad :: Γ) bad 0 := take List.mem_cons_self
  have i : Pr (bad :: Γ) (.imp (.mem t u) (.imp (rename (atSlot t) v) .bot)) 2 :=
    specialize z t (by simp only [ask,depth] at sm ⊢; omega)
  have no := ap (ap i (live.weaken (fun _ h => .tail _ h))) (yes.weaken (fun _ h => .tail _ h))
  exact no.impI.enlarge (max_le le_rfl (cost sm)) (by omega)

theorem Ready.lt (s : Ready Γ u k l) : Pr Γ (.mem k l) 0 :=
  take (s _ List.mem_cons_self)

theorem Ready.huge (s : Ready Γ u k l) : Pr Γ (big k l) 0 :=
  take (s _ (.tail _ List.mem_cons_self))

theorem Ready.old (s : Ready Γ u k l) (i : Pr Γ (.mem a k) d) :
    Pr Γ (.mem a u) (d+3) := by
  have z : Pr Γ (low u k) 0 := take (s _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have x : Pr Γ (.imp (.mem a k) (.mem a u)) 2 := specialize z a (by simp only [depth]; decide)
  exact pad (ap x i) (by omega)

theorem Ready.descend (s : Ready Γ u k l) (i : Pr Γ (.mem a u) d)
    (j : Pr Γ (.mem b u) d) (h : Pr Γ (big a b) e) :
    Pr Γ (inner u a b) (max d e+8) := by
  have z : Pr Γ (down u) 0 := take (s _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have y := depthInner
  have t := depthBig
  have v := specialize z a (by
    simp only [depth,inner,big,depth_rename]; omega)
  simp only [rename,atBig,atInner] at v
  have w : Pr Γ (.all (.imp (.mem 0 u.succ) (.imp (big a.succ 0) (inner u.succ a.succ 0))))
      (max 2 d+1) := ap v i
  have r := specialize w b (by simp only [depth,inner,big,depth_rename]; omega)
  simp only [rename,atBig,atInner] at r
  exact pad (ap (ap r j) h) (by omega)

theorem Ready.source (s : Ready Γ u k l) (i : Pr Γ (.mem b k) d) :
    Pr Γ (ex (firstRow b k)) (d+96) := by
  have z : Pr Γ (first k l) 0 :=
    take (s _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have v := depthBig
  have f := specialize z b (by
    simp only [firstRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,firstRow,Line.rename_and,atBig] at f
  have c : Pr Γ (ex (firstRow b l)) (d+60) := by
    refine Deriv.exI k ?_ (cost (by
      simp only [firstRow,big,depth,depth_and,depth_ex,depth_rename]; omega))
    simp only [firstRow,Line.rename_and,rename,atBig]
    have a := s.lt.andI s.huge (cost (by simp only [depth_and,depth,big,depth_rename]; omega))
    exact pad (i.andI a (cost (by simp only [depth_and,depth,big,depth_rename]; omega))) (by omega)
  exact pad (ap (ap f i) c) (by omega)

theorem Ready.target (s : Ready Γ u k l) (i : Pr Γ (.mem g k) d)
    (j : Pr Γ (.mem a k) d) (y : Pr Γ (big a k) d) :
    Pr Γ (ex (nextRow g a k)) (d+96) := by
  have z : Pr Γ (next k l) 0 :=
    take (s _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
  have v := depthBig
  have b := specialize z g (by
    simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,nextRow,Line.rename_and,atBig] at b
  have w : Pr Γ (.all (.imp (.mem 0 k.succ)
      (.imp (ex (nextRow g.succ 0 l.succ)) (ex (nextRow g.succ 0 k.succ))))) (max 2 d+1) :=
    ap b i
  have f := specialize w a (by
    simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega)
  simp only [rename,Line.rename_ex,nextRow,Line.rename_and,atBig] at f
  have c : Pr Γ (ex (nextRow g a l)) (d+60) := by
    refine Deriv.exI k ?_ (cost (by
      simp only [nextRow,big,depth,depth_and,depth_ex,depth_rename]; omega))
    simp only [nextRow,Line.rename_and,rename,atBig]
    have r := s.lt.andI y (cost (by simp only [depth_and,depth,big,depth_rename]; omega))
    exact pad (i.andI r (cost (by simp only [depth_and,depth,big,depth_rename]; omega))) (by omega)
  exact pad (ap (ap f j) c) (by omega)

/-- An ordinal of the critical rank is an arbitrary fresh argument. -/
def branch (Γ : List (HF.Formula n)) (u : Fin n) :=
  ord u.succ 0 :: HF.Formula.mem 0 u.succ :: Γ.map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (u : Fin n) : Force.extend Fin.succ Γ (branch Γ u) :=
  fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))

theorem Ready.bound (s : Ready Γ u k l) : Pr (branch Γ u) (.mem 0 k.succ) 8 := by
  have z : Pr (branch Γ u) (cut u.succ k.succ) 0 :=
    take ((s.map (into Γ u)) _ (.tail _ (.tail _ List.mem_cons_self)))
  have v := depthOrd
  have f := specialize z 0 (by simp only [ord,depth,depth_rename]; omega)
  simp only [rename,atOrd] at f
  have a : Pr (branch Γ u) (.mem 0 u.succ) 0 := take (.tail _ List.mem_cons_self)
  have b : Pr (branch Γ u) (ord u.succ 0) 0 := take List.mem_cons_self
  exact pad (ap (ap f a) b) (by decide)

theorem close {v : HF.Formula (n+1)}
    (h : Pr (branch Γ u) v d) (sm : depth v ≤ 768) :
    Pr Γ (.all (.imp (.mem 0 u.succ) (.imp (ord u.succ 0) v))) (d+8) := by
  have e := depthOrd
  unfold branch at h
  apply h.impI.impI.allI.enlarge _ le_rfl
  simp only [price,R,ord,depth_rename,depth]
  omega

end Q5Bounds.Frontend.SetProof.Measure
end
