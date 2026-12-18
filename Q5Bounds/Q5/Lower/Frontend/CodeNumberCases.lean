import Q5Bounds.Q5.Lower.Frontend.CodeNumberCasesBase

/-! # A number is empty or the successor of a number belonging to it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {s x a b z X Y : Fin n} {f : Fin n → Fin m}

namespace NumberCases

theorem Separate.map (h : Separate Γ) (i : Force.extend f Γ Δ) : Separate Δ :=
  fun j => h (comp i j)

private theorem contradiction (E : Order.EqEnv Γ) (h : Exclude Γ X s) (S : Separate Γ)
    (u : Pf Γ (induct X) 0) (num : Pf Γ (number a) 512)
    (bad : Pf Γ (.eq a s) 512 ∨ Pf Γ (.mem s a) 512) : Pf Γ .bot 864 := by
  let P := cutSet X.succ s.succ 0
  let D := P :: Γ.map (rename Fin.succ)
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=P)
  have c : Pf D P 0 := get List.mem_cons_self
  have ix : Pf D (induct X.succ) 0 := carry i u
  have iy := retain (E.map i) (h.map i) c ix
  have n : Pf D (number a.succ) 512 := carry i num
  have k : Pf D ((induct 0).imp (.mem a.succ 0)) 514 :=
    (n.allE 0).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have l := ap ((atPoint c a.succ).left (of_decide_eq_true rfl)) (ap k iy)
  have q := l.right (of_decide_eq_true rfl)
  have r : Pf D .bot 816 := by
    rcases bad with b | b
    · exact ap (q.left (of_decide_eq_true rfl)) (carry i b)
    · exact ap (q.right (of_decide_eq_true rfl)) (carry i b)
  exact (S (sameContext Γ) X s).exE (q:=.bot) r (of_decide_eq_true rfl)
    (by change 24+64 ≤ K; decide)

private theorem different (E : Order.EqEnv Γ) (n : Pf Γ (N (.mem b X)) 0)
    (m : Pf Γ (.mem z X) 24) : Pf Γ (N (.eq z b)) 602 := by
  let p := HF.Formula.eq z b
  have e : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have v := ap ((E.push p).mem e ((E.push p).refl X)) (Order.extra p m)
  exact (ap (Order.extra p n) v).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

theorem memberNumber (E : Order.EqEnv Γ) (S : Separate Γ)
    (num : Pf Γ (number a) 512) (m : Pf Γ (.mem b a) 512) :
    Pf Γ (number b) 880 := by
  let P := induct (0 : Fin (n+1))
  let q := N (HF.Formula.mem b.succ 0)
  let D := q :: P :: Γ.map (rename Fin.succ)
  have i := comp (Atoms.Mem.bind (Γ:=Γ) (a:=P)) (addContext _ q)
  have no : Pf D q 0 := get List.mem_cons_self
  have h : Exclude D 0 b.succ := {
    zero j _ _ t := different ((E.map i).map j) (carry j no) t
    step j _ _ _ t := different ((E.map i).map j) (carry j no) t }
  have old : Pf D P 0 := get (.tail _ List.mem_cons_self)
  have k := contradiction (a:=a.succ) (E.map i) h (S.map i) old (carry i num) (.inr (carry i m))
  refine k.impI.classical.impI.allI.enlarge ?_ le_rfl
  exact max_le (max_le (max_le (max_le le_rfl (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

private theorem notEmptyAt (E : Order.EqEnv Γ) (no : Pf Γ (N (empty a)) 0)
    (h : Pf Γ (empty z) 24) : Pf Γ (N (.eq z a)) 602 := by
  let p := HF.Formula.eq z a
  have e : Pf (p :: Γ) p 2 := get List.mem_cons_self
  have l := (E.push p).substitute (empty (0 : Fin 1)) (by decide)
    (fun _ => z) (fun _ => a) (fun _ => e)
  have g : Pf (p :: Γ) (empty a) 96 := ap l (Order.extra p h)
  exact (ap (Order.extra p no) g).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem notStepAt (E : Order.EqEnv Γ) (no : Pf Γ (N (prior a)) 0)
    (h : Pf Γ (successor x z) 24) : Pf Γ (N (.eq z a)) 602 := by
  let p := HF.Formula.eq z a
  have e : Pf (p :: Γ) p 2 := get List.mem_cons_self
  have eqs : ∀ i, Pf (p :: Γ) (.eq (two x z i) (two x a i)) 2 :=
    Fin.cases ((E.push p).refl x) (Fin.cases e (fun i => i.elim0))
  have l := (E.push p).substitute (successor (0 : Fin 2) 1) (by decide)
    (two x z) (two x a) eqs
  have g : Pf (p :: Γ) (successor x a) 256 := pad (ap l (Order.extra p h)) (by decide)
  have r : Pf (p :: Γ) (prior a) 548 := by
    refine Deriv.exI x ?_ (of_decide_eq_true rfl)
    exact (selfMember (E.push p) g).andI g (of_decide_eq_true rfl)
  exact (ap (Order.extra p no) r).impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) (by decide)

private theorem predecessor (E : Order.EqEnv Γ) (S : Separate Γ)
    (i : Pf Γ seed 0) (num : Pf Γ (number a) 512)
    (h : Pf Γ (N (empty a)) 0) : Pf Γ (prior a) 922 := by
  let q := N (prior a)
  let P := induct (0 : Fin (n+1))
  let D := P :: (q :: Γ).map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=q :: Γ) (a:=P)
  have k := comp (addContext Γ q) j
  have r : Pf D (N (prior a.succ)) 0 := carry j (get (u:=q) List.mem_cons_self)
  have v : Pf D (N (empty a.succ)) 0 := carry k h
  have t : Exclude D 0 a.succ := {
    zero g _ e _ := notEmptyAt ((E.map k).map g) (carry g v) e
    step g _ _ s _ := notStepAt ((E.map k).map g) (carry g r) s }
  have b := contradiction (a:=a.succ) (E.map k) t (S.map k) (get List.mem_cons_self)
    (carry k num) (.inl (pad ((E.map k).refl a.succ) (by decide)))
  have m := (Order.extra q i).exE (q:=.bot) b (of_decide_eq_true rfl) (by change 24+64 ≤ K; decide)
  refine m.impI.classical.enlarge ?_ le_rfl
  exact max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem decompose (E : Order.EqEnv Γ) (S : Separate Γ)
    (i : Pf Γ seed 0) (n : Pf Γ (number a) 512) : Pf Γ (casesAt a) 990 := by
  let q := N (empty a)
  let P := andF (HF.Formula.mem 0 a.succ) (successor 0 a.succ)
  let D := P :: (q :: Γ).map (rename Fin.succ)
  have j := Atoms.Mem.bind (Γ:=q :: Γ) (a:=P)
  have k := comp (addContext Γ q) j
  have p := predecessor (E.push q) (S.map (addContext Γ q)) (Order.extra q i)
    (Order.extra q n) (get List.mem_cons_self)
  have r : Pf D P 0 := get List.mem_cons_self
  have m := r.left (of_decide_eq_true rfl)
  have b := memberNumber (a:=a.succ) (b:=0) (E.map k) (S.map k) (carry k n) (pad m (by decide))
  have u := b.andI (r.right (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have v := m.andI u (of_decide_eq_true rfl)
  have e : Pf (q :: Γ) (previous a) 988 := p.exE (v.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact e.impI.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
