import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBase

/-! # The table of least bounds is functional on all entries

Decode the supplied pair witness against the pair selected by Separation.
Check uniqueness then puts the two minimality clauses on the same name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

private theorem selected (E : Order.EqEnv Γ)
    (p : Pf Γ (ordered j b z) 24) (r : Hit Γ (recordAt z d κ x y) 0) :
    Pf Γ (value j b κ) 1568 := by
  have l := ((E.push (ordered j b z)).push (ordered x y z)).injective
    (x:=x) (y:=y) (u:=j) (v:=b) (w:=z) List.mem_cons_self (.tail _ List.mem_cons_self)
  have q := Order.extra (ordered j b z) r.right.left.pf
  have a := (l.1.inlineProof q).inlineProof p
  have c := (l.2.inlineProof q).inlineProof p
  have u : ∀ i, Pf Γ (.eq (three x y κ i) (three j b κ i)) 568 := by
    refine Fin.cases a (Fin.cases c (Fin.cases ?_ (fun i => i.elim0)))
    exact pad (E.refl κ) (by decide)
  have s := valueDepth (0 : Fin 3) 1 2
  have t := E.substitute (value (0 : Fin 3) 1 2) (s.trans (by decide))
    (three x y κ) (three j b κ) u
  rw [renValue,renValue] at t
  exact pad (ap t r.right.right.pf) (by omega)

private theorem fromPair (E : Order.EqEnv Γ)
    (a : Pf Γ (spec R C d κ) 0) (p : Hit Γ (andF (ordered j b z) (.mem z R)) 0) :
    Pf Γ (value j b κ) 1670 := by
  have u := ((point a z).left.ap p.right.pf).right
  let q := recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0
  have t : Hit Γ (ex (ex q)) 51 := u
  have i := comp (Order.added (ex q) Γ) (Order.added q _)
  have v := carry i p.left.pf
  rw [Graph.orderedEq] at v
  have w := selected (E.map i) v t.opened.opened
  have e : Goal (ex q :: Γ.map (rename Fin.succ)) (value j.succ b.succ κ.succ) (1568+48) := by
    apply t.opened.elim
    rw [renValue]
    exact done w
  apply pad (d:=1616+48) _ (by decide)
  refine Hit.elim (e:=1616) t ?_ (small (valueDepth ..))
  rw [renValue]
  exact e

theorem decode (E : Order.EqEnv Γ) (a : Pf Γ (spec R C d κ) 0)
    (e : Pf Γ (entry R j b) 0) : Pf Γ (value j b κ) 1740 := by
  let p := andF (ordered j.succ b.succ 0) (HF.Formula.mem 0 R.succ)
  have t : Hit Γ (ex p) 0 := ⟨e,of_decide_eq_true rfl⟩
  have i := Order.added p Γ
  have s := carry i a
  rw [renSpec] at s
  apply pad (d:=1670+48) _ (by decide)
  refine Hit.elim (e:=1670) t ?_ (small (valueDepth ..))
  rw [renValue]
  exact done (fromPair (E.map i) s t.opened)

private theorem shiftMinimum (E : Order.EqEnv Γ) (eq : Pf Γ (.eq v u) T)
    (p : Pf Γ (minimal v b) 24) : Pf Γ (minimal u b) (T+900) := by
  have i : ∀ j, Pf Γ (.eq (two v b j) (two u b j)) T := by
    refine Fin.cases eq (Fin.cases ?_ (fun j => j.elim0))
    exact pad (E.refl b) (by decide)
  have s := minDepth (0 : Fin 2) 1
  have a := E.substitute (minimal (0 : Fin 2) 1) (s.trans (by decide)) (two v b) (two u b) i
  rw [renMin,renMin] at a
  apply pad (ap a p)
  unfold T
  omega

private theorem avoid (a : Pf Γ (minimal u b) (T+900)) (c : Pf Γ (minimal u s) (T+900)) :
    Pf Γ (N (.mem b s)) (T+930) := by
  have i := (Hit.mk a (small (minDepth ..))).left
  have k := (Hit.mk c (small (minDepth ..))).right.atSlot b
  simp only [rename,renBounded] at k
  have bot := ((k.under (.mem b s)).ap (get (d:=0) List.mem_cons_self)).ap
    (Order.extra _ i.pf)
  apply bot.pf.impI.enlarge _ (by decide)
  simp only [price,K,depth]; decide

private theorem agreeChecks (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (gap : Pf Γ (Ordinals.gap b s) (2^110+54))
    (l : Hit Γ (andF (checkAt u j) (minimal u b)) 0)
    (r : Hit Γ (andF (checkAt v j) (minimal v s)) 0) :
    Pf Γ (.eq b s) (T+932) := by
  have vu := ch (Force.sameContext Γ) j v u (pad r.left.pf (by decide)) (pad l.left.pf (by decide))
  have a := pad (e:=T+900) l.right.pf (by decide)
  have c := shiftMinimum o.ground.equality vu r.right.pf
  exact ap (ap gap (avoid a c)) (avoid c a)

private theorem agreeValues (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24)
    (l : Hit Γ (value j b κ) 0) (r : Hit Γ (value j s κ) 0) : Pf Γ (.eq b s) (T+1028) := by
  have a := ordOfReg reg
  have gap := o.compare (pad (ordinalDown a l.left.pf) (by decide))
    (pad (ordinalDown a r.left.pf) (by decide))
  let p := andF (checkAt 0 j.succ) (minimal 0 b.succ)
  let q := andF (checkAt 0 j.succ.succ) (minimal 0 s.succ.succ)
  have i := Order.added p Γ
  let Ξ := p :: Γ.map (rename Fin.succ)
  have k := Order.added q Ξ
  have a' := l.right.opened
  have b' := r.map i
  rw [renValue] at b'
  have u := a'.map k
  rw [Line.rename_and,renCheck,renMin] at u
  have g := comp i k
  have eq := agreeChecks (o.map g) (ch.map g) (carry g gap) u b'.right.opened
  have h := b'.right.pf.exE (q:=.eq b.succ s.succ) eq (Order.room b'.right.size)
    (of_decide_eq_true rfl)
  exact l.right.pf.exE (q:=.eq b s) h (Order.room l.right.size) (of_decide_eq_true rfl)

private theorem entriesAgree (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24) (a : Pf Γ (spec R C d κ) 0)
    (l : Pf Γ (entry R j b) 0) (r : Pf Γ (entry R j s) 0) : Pf Γ (.eq b s) (T+1034) := by
  have i := comp (Force.addContext Γ (value j b κ)) (Force.addContext _ (value j s κ))
  have u := agreeValues (j:=j) (b:=b) (s:=s) (κ:=κ) (o.map i) (ch.map i)
    (Order.extra _ (Order.extra _ reg))
    ⟨get (.tail _ List.mem_cons_self),small (valueDepth ..)⟩
    ⟨get List.mem_cons_self,small (valueDepth ..)⟩
  have h := decode o.ground.equality a l
  have t := decode o.ground.equality a r
  apply (h.cut ((Order.extra _ t).cut u)).enlarge _ (by decide)
  have hl := valueDepth j b κ
  have hr := valueDepth j s κ
  simp only [price,depth,K]
  omega

theorem functionalTable (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ)
    (reg : Pf Γ (regularF κ) 24) (a : Pf Γ (spec R C d κ) 0) :
    Pf Γ (functional R) (T+2048) := by
  let l := entry R.succ.succ.succ 2 1
  let r := entry R.succ.succ.succ 2 0
  have fresh (k : Nat) (A : List (HF.Formula k)) :
      Force.extend Fin.succ A (A.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := comp (comp (comp (fresh _ Γ) (fresh _ _)) (fresh _ _))
    (comp (Force.addContext _ l) (Force.addContext _ r))
  have v := carry e reg
  have w := carry e a
  rw [renReg] at v
  rw [renSpec] at w
  have t := entriesAgree (j:=2) (b:=1) (s:=0) (o.map e) (ch.map e) v w
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have out : Goal Γ (functional R) (T+1034+16) :=
    (done t).imp.imp.all.all.all
  have u (x y z : Fin (n+3)) : depth (entry x y z) = 24 := rfl
  exact pad (out (by simp only [functional,depth,u]; decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
