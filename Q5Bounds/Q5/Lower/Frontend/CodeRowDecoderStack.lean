import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround

/-! # Closing a live assignment under a new head

The decoder quantifies over every stack satisfying the ordered pair
law. Closure of the region first gives one such stack. Extensionality
identifies this witness with the stack actually supplied to the decoder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open private scope scopeEnv scopeMem witnesses openOrdered partsOf
  from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare
variable {n : Nat} {Γ : List (HF.Formula n)} {x y u v w z a b : Fin n}

private theorem inclusion (p : Pf Γ (doubleton x y u) 320) (q : Pf Γ (doubleton x y v) 320)
    (w : Fin n) : Pf Γ (.imp (.mem w u) (.mem w v)) 350 := by
  let T := orF (.eq w x) (.eq w y)
  have hit {s : Fin n} (h : Pf Γ (doubleton x y s) 320) :
      Pf Γ (andF (.imp (.mem w s) T) (.imp T (.mem w s))) 322 :=
    (h.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  let P := HF.Formula.mem w u
  have l := extra P ((hit p).left (of_decide_eq_true rfl))
  have r := extra P ((hit q).right (of_decide_eq_true rfl))
  exact (ap r (ap l (get (d:=0) List.mem_cons_self))).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem doubleEq (E : Env Γ) (p : Pf Γ (doubleton x y u) 320)
    (q : Pf Γ (doubleton x y v) 320) : Pf Γ (.eq u v) 384 := by
  have h : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
      (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp E.ext
  have p' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ u.succ) 320 := p.subst Fin.succ
  have q' : Pf (Γ.map (rename Fin.succ)) (doubleton x.succ y.succ v.succ) 320 := q.subst Fin.succ
  have b := (inclusion p' q' 0).andI (inclusion q' p' 0) (of_decide_eq_true rfl)
  exact (((h.allE u).allE v).mp b.allI).enlarge (of_decide_eq_true rfl) (by decide)

private theorem outerEq (E : Env Γ) (l : Pf Γ (doubleton x y z) 48)
    (r : Pf Γ (doubleton u v w) 48) (i : Pf Γ (.eq x u) 384)
    (j : Pf Γ (.eq y v) 384) : Pf Γ (.eq z w) 704 := by
  have m : Order.AtRank.Agree K Γ (three x y z) (three u v z) 389 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))
    · exact ⟨pad i (by decide),E.symm i⟩
    · exact ⟨pad j (by decide),E.symm j⟩
    · have t := pad (e:=389) (E.refl z) (by decide)
      exact ⟨t,t⟩
  have move := Order.AtRank.congr E.toEqEnv (doubleton (0 : Fin 3) 1 2)
    (of_decide_eq_true rfl) _ _ m (by decide)
  have l' : Pf Γ (doubleton u v z) 538 := ap move l
  let T := doubleton u v z
  have e := doubleEq (E.push T) (u:=z) (v:=w) (x:=u) (y:=v)
    (get List.mem_cons_self) (extra T (pad r (by decide)))
  exact (l'.cut e).enlarge (of_decide_eq_true rfl) (by decide)

theorem Env.pairDetermined (E : Env Γ) (l : Pf Γ (ordered x y z) 24)
    (r : Pf Γ (ordered x y w) 24) : Pf Γ (.eq z w) 896 := by
  let Δ := scope Γ x y z
  let Θ := scope Δ x.succ.succ y.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv E x y z) x.succ.succ y.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ z.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y z) List.mem_cons_self
      x.succ.succ y.succ.succ w.succ.succ)
  have right : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ w.succ.succ.succ.succ 1 0 :=
    partsOf List.mem_cons_self
  have i := doubleEq k (pad left.singleton (by decide)) (pad right.singleton (by decide))
  have j := doubleEq k (pad left.both (by decide)) (pad right.both (by decide))
  have out := outerEq k left.outer right.outer i j
  have h : Pf Δ (ordered x.succ.succ y.succ.succ w.succ.succ) 24 := raise _ (raise _ r)
  refine openOrdered (d:=800) l ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (d:=704) (p:=.eq z.succ.succ w.succ.succ) h out (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed

namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and)
open SetArithmetic (rename)
open Strong (Pf get pad ap extra fit)
open HistoryAgreement.Graph (Ground within pairClosure)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {U x h τ v : Fin n}

private theorem chooseStack (G : Ground Γ U) (ux : Pf Γ (.mem x U) 8192)
    (uh : Pf Γ (.mem h U) 0) : Pf Γ (within U h x) 8193 := by
  have r := G.closed
  have d : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]
    decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at r d
  have f := r.right (fit (by omega))
  rw [depth_and] at d
  have p : Pf Γ (pairClosure U) 144 := f.right (fit (by omega))
  have t : Pf Γ ((HF.Formula.mem h U).imp
      (.all (.imp (.mem 0 U.succ) (within U.succ h.succ 0)))) 146 :=
    (p.allE h).enlarge (of_decide_eq_true rfl) le_rfl
  have k : Pf Γ ((HF.Formula.mem x U).imp (within U h x)) 149 :=
    ((ap t uh).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap k ux

private theorem compareStack (E : AddSeed.Env Γ) (l : Pf Γ (ordered h x v) 24)
    (r : Pf Γ (ordered h x τ) 0) : Pf Γ (.eq v τ) 920 := by
  let L := ordered h x v
  let R := ordered h x τ
  have t := ((E.push L).push R).pairDetermined (x:=h) (y:=x) (z:=v) (w:=τ)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have u : Pf (R :: L :: Γ) (.eq v τ) 896 := t.enlarge (by decide) le_rfl
  exact (l.cut ((extra L r).cut u)).enlarge (of_decide_eq_true rfl) (by decide)

theorem liveStack (G : Ground Γ U) (ux : Pf Γ (.mem x U) 8192)
    (uh : Pf Γ (.mem h U) 0) (p : Pf Γ (ordered h x τ) 0) :
    Pf Γ (.mem τ U) 8448 := by
  let A := andF (.mem 0 U.succ) (ordered h.succ x.succ 0)
  let Δ := A :: Γ.map (rename Fin.succ)
  have a : Pf Δ A 0 := get List.mem_cons_self
  have E := G.env.next A
  have e := compareStack E (v:=0) (x:=x.succ) (h:=h.succ) (τ:=τ.succ)
    (a.right (of_decide_eq_true rfl)) (Strong.raise A p)
  have move := Order.AtRank.mem (by decide) E.toEqEnv e
    (Order.AtRank.refl (k:=Strong.K) (by decide) E.toEqEnv U.succ)
  have b := ap move (a.left (of_decide_eq_true rfl))
  exact pad ((chooseStack G ux uh).exE (p:=A) (q:=.mem τ U) b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
