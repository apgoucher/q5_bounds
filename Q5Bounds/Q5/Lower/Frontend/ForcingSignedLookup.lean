import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrdered
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTable
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureBase

/-! # Entries and table lookups in a closed room -/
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

open GraphKit.Table (hasF)
open Q5Bounds.Choice.SetForcing (atomic)
variable {g t : Fin n}

private theorem convertAt {A B : HF.Formula (n+1)} (U : Fin n)
    (s : depth A ≤ 64) (r : depth B ≤ 64)
    (l : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ A 0 → Pf Δ (.mem 0 U.succ) h ∧ Pf Δ B h)
    (b : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (.mem 0 U.succ) 0 → Pf Δ B 0 → Pf Δ A h) :
    Reading Γ (ex A) (askAt U B) 96 (h+64) := by
  refine ⟨by rw [depth_ex]; omega,by simp only [askAt,depth]; omega,?_,?_⟩
  · let Ξ := A :: (ex A :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ Ξ := fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
    have f := l i (get List.mem_cons_self)
    have t := freshAt (U:=U) f.1 f.2 (by omega)
    have z : Pf (ex A :: Γ) (ex A) 0 := get List.mem_cons_self
    have u := z.exE (q:=askAt U B) t (by simp only [price,K,depth_ex]; omega)
      (by simp only [price,K,askAt,depth]; omega)
    apply u.impI.enlarge _ (by omega)
    simp only [price,K,depth_ex,askAt,depth]; omega
  · let Ξ := B :: .mem 0 U.succ :: (askAt U B :: Γ).map (rename Fin.succ)
    have i : Force.extend Fin.succ Γ Ξ :=
      fun _ m => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem m)))
    have f := b i (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have t := f.exFresh (by simp only [price,K,depth_ex]; omega)
    have z : Pf (askAt U B :: Γ) (askAt U B) 0 := get List.mem_cons_self
    have u := openAt (v:=ex A) z t (by omega) (by rw [depth_ex]; omega)
    apply u.impI.enlarge _ (by omega)
    simp only [price,K,depth_ex,askAt,depth]; omega

private theorem relBody (U : Fin n) (P Q : HF.Formula (n+1)) :
    rel (ex (andF P Q)) U id = askAt U (andF (rel P U.succ id) (rel Q U.succ id)) := by
  have i : (Fin.cases 0 (Fin.succ ∘ id) : Fin (n+1) → Fin (n+1)) = id :=
    funext (Fin.cases rfl fun _ => rfl)
  change rel (.imp (.all (.imp (andF P Q) .bot)) .bot) U id = _
  rw [rel,rel,rel,i]
  rfl

theorem entryRead (b : Box Γ U h) (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mg : Pf Γ (.mem g U) h) :
    Reading Γ (entry g x y) (rel (entry g x y) U id) 96 (h+500) := by
  let P := ordered x.succ y.succ 0
  let Q := rel P U.succ id
  let M := HF.Formula.mem 0 g.succ
  have pay := b.paid
  change Reading Γ (ex (andF P M)) (rel (ex (andF P M)) U id) 96 (h+500)
  rw [relBody]
  have a0 : depth (andF P M) ≤ 64 := of_decide_eq_true rfl
  have a1 : depth (andF Q M) ≤ 64 := by
    have l := Measure.relDepth P U.succ id
    have l' : depth P = 19 := rfl
    simp only [depth_and,M,Q,depth]
    omega
  have c0 : price (andF P M) ≤ K := by unfold price K; omega
  have c1 : price (andF Q M) ≤ K := by unfold price K; omega
  refine convertAt (Γ:=Γ) (A:=andF P M) (B:=andF Q M) (h:=h+436) U
    a0 a1 ?_ ?_
  · intro Δ j a
    have k := b.map j
    have m : Pf Δ M 24 := a.right c0
    have o : Pf Δ P 24 := a.left c0
    have v := k.below (x:=g.succ) (y:=0) (carry j mg) (Force.pad m (by omega))
    have t := ordRead (x:=x.succ) (y:=y.succ) (h:=h+30)
      (k.grow (by omega)) (Force.pad (carry j mx) (by omega)) (Force.pad (carry j my) (by omega)) v
    have q : Pf Δ Q (h+391) := Force.pad (Force.ap t.read o) (by omega)
    exact ⟨Force.pad v (by omega),Force.pad (q.andI m c1) (by omega)⟩
  · intro Δ j v a
    have m : Pf Δ M 24 := a.right c1
    have o : Pf Δ Q 24 := a.left c1
    have t := ordRead (x:=x.succ) (y:=y.succ) (z:=0) (b.map j)
      (carry j mx) (carry j my) (Force.pad v (by omega))
    have q : Pf Δ P (h+361) := Force.pad (Force.ap t.write o) (by omega)
    exact Force.pad (q.andI m c0) (by omega)

theorem hasRead (b : Box Γ U h) (mp : Pf Γ (.mem p U) h)
    (mx : Pf Γ (.mem x U) h) (my : Pf Γ (.mem y U) h)
    (mt : Pf Γ (.mem t U) h) :
    Reading Γ (hasF t p x y) (rel (hasF t p x y) U id) 96 (h+680) := by
  let P := ordered p.succ x.succ 0
  let Q := entry t.succ 0 y.succ
  let P' := rel P U.succ id
  let Q' := rel Q U.succ id
  have pay := b.paid
  change Reading Γ (ex (andF P Q)) (rel (ex (andF P Q)) U id) 96 (h+680)
  rw [relBody]
  have a0 : depth (andF P Q) ≤ 64 := of_decide_eq_true rfl
  have a1 : depth (andF P' Q') ≤ 64 := by
    have l := Measure.relDepth P U.succ id
    have l' : depth P = 19 := rfl
    have m := Measure.relDepth Q U.succ id
    have m' : depth Q = 24 := rfl
    simp only [depth_and,P',Q']
    omega
  have c0 : price (andF P Q) ≤ K := by unfold price K; omega
  have c1 : price (andF P' Q') ≤ K := by unfold price K; omega
  refine convertAt (Γ:=Γ) (A:=andF P Q) (B:=andF P' Q') (h:=h+616) U
    a0 a1 ?_ ?_
  · intro Δ j a
    have k := b.map j
    have o : Pf Δ P 24 := a.left c0
    have m : Pf Δ Q 24 := a.right c0
    have v := k.pair (x:=p.succ) (y:=x.succ) (z:=0) (carry j mp) (carry j mx) o
    have r := ordRead (x:=p.succ) (y:=x.succ) (h:=h+33)
      (k.grow (by omega)) (Force.pad (carry j mp) (by omega)) (Force.pad (carry j mx) (by omega)) v
    have s := entryRead (y:=y.succ) (g:=t.succ) (h:=h+33)
      (k.grow (by omega)) v (Force.pad (carry j my) (by omega)) (Force.pad (carry j mt) (by omega))
    have f : Pf Δ P' (h+394) := Force.pad (Force.ap r.read o) (by omega)
    have g : Pf Δ Q' (h+534) := Force.pad (Force.ap s.read m) (by omega)
    exact ⟨Force.pad v (by omega),Force.pad (f.andI g c1) (by omega)⟩
  · intro Δ j v a
    have o : Pf Δ P' 24 := a.left c1
    have m : Pf Δ Q' 24 := a.right c1
    have r := ordRead (x:=p.succ) (y:=x.succ) (z:=0)
      (b.map j) (carry j mp) (carry j mx) (Force.pad v (by omega))
    have s := entryRead (x:=0) (y:=y.succ) (g:=t.succ)
      (b.map j) (Force.pad v (by omega)) (carry j my) (carry j mt)
    have f : Pf Δ P (h+361) := Force.pad (Force.ap r.write o) (by omega)
    have g : Pf Δ Q (h+501) := Force.pad (Force.ap s.write m) (by omega)
    exact Force.pad (f.andI g c0) (by omega)

private theorem localLookups (b : Box Γ U h) (pay : T+709 ≤ h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h) :
    Lookups Γ E U X Y (h+710) := by
  have cond (p) (v : Pf Γ (valid E p) (T+709)) := b.below c (Force.pad v pay)
  have name (x) (v : Pf Γ (named E x) (T+709)) := b.below s (Force.pad v pay)
  refine ⟨fun p v => Force.pad (cond p v) (by omega),fun x v => Force.pad (name x v) (by omega),?_,?_⟩
  · intro p q vp vq
    exact (entryRead (h:=h+30) (b.grow (by omega)) (cond q vq) (cond p vp) (Force.pad d (by omega))).grow
      (by decide) (by omega)
  · intro z i p x y vp vx vy
    have v : Pf Γ (.mem z U) h := i.elim (fun t => t.symm ▸ l) (fun t => t.symm ▸ r)
    exact (hasRead (h:=h+30) (b.grow (by omega)) (cond p vp) (name x vx) (name y vy)
      (Force.pad v (by omega))).grow (by decide) (by omega)

/-- Guarded room evaluation uses only closure, membership in the room and
the registered table definitions at the slots of the respective site. -/
theorem roomOfBox (b : Box Γ U h) (pay : T+709 ≤ h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h)
    (e : Pf Γ (spec atomic.equal E X) h) (m : Pf Γ (spec atomic.member E Y) h) :
    Room Γ E U X Y (h+747) := by
  intro n' Δ f i
  refine fromTables (U:=U) (h:=h+710) (by omega) (Force.pad e (by omega)) (Force.pad m (by omega)) ?_ i
  intro m' Λ g j
  exact localLookups (E:=E.map g) (X:=g X) (Y:=g Y) (b.map j) pay
    (carry j c) (carry j d) (carry j s) (carry j l) (carry j r)

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
