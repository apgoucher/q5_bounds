import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingSupply
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

/-! # Ground induction obtaining the checked moves at all earlier indices

The induction predicate has nine parameters and includes the forcing
translation of the existential in the real order, at the given condition.
The truth of the predicate at a stage licenses a fresh allocation for
that particular stage.
-/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_ex depth_rename)
open HeadForcing.Dependent (Link History openEx)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
variable {n m d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x a i b : Fin n}

open GroundRules (Rule)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit done renOrd trans)
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open Source.Forcing.Realize.Critical (forceDepth)
namespace Coverage

def clause (w : Site n) (q η Y B F S a : Fin n) : HF.Formula n :=
  .imp (.mem a η) (.all (.imp (checkAt 0 a.succ)
    (present (w.map Fin.succ) q.succ 0 Y.succ B.succ F.succ S.succ)))

def earlier (w : Site n) (q η Y B F S a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (clause (w.map Fin.succ) q.succ η.succ
    Y.succ B.succ F.succ S.succ 0))

def testAt : HF.Formula 10 :=
  clause ⟨1,2,3⟩ 4 5 6 7 8 9 0

def args (w : Site n) (q η Y B F S : Fin n) : Fin 9 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases w.names (slots q η Y B F S)))

theorem clauseMap (f : Fin n → Fin m) : rename f (clause w q η Y B F S a) =
    clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a) := by
  rw [clause,rename,rename,rename,rename,Decide.renCheck,presentMap]
  rfl

theorem earlierMap (f : Fin n → Fin m) : rename f (earlier w q η Y B F S a) =
    earlier (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a) := by
  simp only [earlier,rename,clauseMap]; rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem budgetFor (e : Nat) (h : e ≤ 80) : 86 + 4 * e ≤ 406 := by omega

private theorem cost (z a b : Fin n) (σ : Fin 5 → Fin n) :
    depth (tr z a b σ (ex resultF)) ≤ 406 :=
  Nat.le_trans (forceDepth (ex resultF) z a b σ) (budgetFor (depth (ex resultF)) presentDepth)

private theorem cap {k : Nat} (P : HF.Formula (k+1)) (a η : Fin k)
    (h : depth P ≤ 406) :
    depth ((HF.Formula.mem a η).imp (.all (.imp (checkAt 0 a.succ) P))) ≤ 410 := by
  have t := Decide.CheckSeparation.checkHeight 0 a.succ
  rw [depth,depth,depth,depth]; omega

theorem size (w : Site n) (q η Y B F S a : Fin n) : depth (clause w q η Y B F S a) ≤ 410 := by
  unfold clause
  apply cap
  unfold present
  exact cost _ _ _ _

theorem earlierSize (w : Site n) (q η Y B F S a : Fin n) : depth (earlier w q η Y B F S a) ≤ 412 := by
  have s := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
  rw [earlier,depth,depth,depth]; omega

theorem testSize : depth testAt ≤ 410 := size (n:=10) ⟨1,2,3⟩ 4 5 6 7 8 9 0

def registration : Rule := Rule.induct testAt (by decide) (testSize.trans (by decide))

def reached (w : Site n) (q η Y B F S : Fin n) :=
  HF.Formula.all (clause (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0)

def progress (w : Site n) (q η Y B F S : Fin n) :=
  HF.Formula.all (.imp (earlier (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0)
    (clause (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0))

theorem reachedMap (f : Fin n → Fin m) : rename f (reached w q η Y B F S) =
    reached (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) := by
  simp only [reached,rename,clauseMap]; rfl

theorem ax (h : GroundRules.Ready Γ [registration]) (w : Site n) (q η Y B F S : Fin n) :
    Pf Γ (.imp (progress w q η Y B F S) (reached w q η Y B F S)) 18 := by
  have a := h.induct (P:=testAt) (a:=by decide) (s:=testSize.trans (by decide))
    List.mem_cons_self (args w q η Y B F S)
  rw [Line.Ground.rename_induction,testAt,clauseMap] at a
  unfold inductionF progressiveF beforeF at a
  rw [clauseMap] at a
  exact a

def Step (Γ : List (HF.Formula n)) (w : Site n) (q η Y B F S : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a i, Pf Δ (.mem a (f η)) 0 → Pf Δ (checkAt i a) 0 →
      Covered Δ (w.map f) (f q) a (f Y) (f B) (f F) (f S) →
      Pf Δ (present (w.map f) (f q) i (f Y) (f B) (f F) (f S)) (2^249+2^248)

private theorem specialise {k : Nat}
    (h : Hit Γ (clause w q η Y B F S a) k)
    (ae : Pf Γ (.mem a η) 1024) (ck : Pf Γ (checkAt i a) 24) :
    Pf Γ (present w q i Y B F S) (max k 1024+4) := by
  unfold clause at h
  have a' := (h.ap ae).atSlot i
  simp only [rename,Decide.renCheck,presentMap] at a'
  have v := a'.ap ck
  exact pad v.pf (by omega)

private theorem prior (o : Pf Γ (ordinalFormula η) 512)
    (h : Pf Γ (earlier w q η Y B F S a) 0) (lt : Pf Γ (.mem a η) 0) :
    Covered Γ w q a Y B F S := by
  intro m Δ f j b i ba ck
  have o' := carry j o
  rw [renOrd] at o'
  have gain := trans (t:=f a) o' (carry j lt) ba
  have u := carry j h
  rw [earlierMap] at u
  have p₀ := Hit.mk u ((earlierSize (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) (f a)).trans (by decide))
  unfold earlier at p₀
  have l := p₀.atSlot b
  simp only [rename,clauseMap] at l
  have p : Hit Δ (clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) b) 25 := l.ap ba
  exact pad (specialise p (pad gain (by decide)) ck) (by decide)

private theorem stage (o : Pf Γ (ordinalFormula η) 512)
    (step : Step Γ w q η Y B F S) :
    Pf Γ (progress w q η Y B F S) (2^249+2^248+14) := by
  let A := earlier (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
  let L := HF.Formula.mem (0:Fin (n+1)) η.succ
  let Δ := L :: A :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have o' := carry j o
  rw [renOrd] at o'
  have h : Covered Δ (w.map Fin.succ) q.succ 0 Y.succ B.succ F.succ S.succ :=
    prior (w:=w.map Fin.succ) (q:=q.succ) (a:=0) (Y:=Y.succ) (B:=B.succ)
      (F:=F.succ) (S:=S.succ) o' (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have k := Order.added (checkAt 0 (0:Fin (n+1)).succ) Δ
  have base : Pf Δ L 0 := get List.mem_cons_self
  have u := step (comp j k) (0:Fin (n+1)).succ 0 (carry k base)
    (get List.mem_cons_self) (h.map k)
  have len : depth (progress w q η Y B F S) ≤ 430 := by
    have l := earlierSize (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    have t := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    rw [progress,depth,depth]; omega
  exact (done u).imp.all.imp.imp.all len

private theorem via (h : Pf Γ (reached w q η Y B F S) 0) :
    Covered Γ w q η Y B F S := by
  intro m Δ f j b i ba ck
  have a := carry j h
  rw [reachedMap] at a
  have sm : depth (reached (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S)) ≤ 430 := by
    have l := size ((w.map f).map Fin.succ) (f q).succ (f η).succ
      (f Y).succ (f B).succ (f F).succ (f S).succ 0
    rw [reached,depth]; omega
  have z := Hit.mk a sm
  unfold reached at z
  have l := z.atSlot b
  rw [clauseMap] at l
  have p : Hit Δ (clause (w.map f) (f q) (f η) (f Y) (f B) (f F) (f S) b) 2 := l
  exact pad (specialise p (pad ba (by decide)) ck) (by decide)

open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

/-- Run the induction once and use the resulting universal at arbitrarily
many arguments under the new ground hypothesis. -/
theorem run {d : Nat} (law : GroundRules.Ready Γ [registration])
    (o : Pf Γ (ordinalFormula η) 512) (step : Step Γ w q η Y B F S)
    (body : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Covered Δ w q η Y B F S → Pf Δ .bot d) :
    Pf Γ .bot (max (2^249+2^248+16) d+4) := by
  let P := reached w q η Y B F S
  have given := ap (ax law w q η Y B F S) (stage o step)
  have post := body (Force.addContext Γ P) (via (w:=w) (q:=q) (η:=η) (Y:=Y) (B:=B) (F:=F) (S:=S) (get List.mem_cons_self))
  have sm : depth P ≤ 430 := by
    have l := size (w.map Fin.succ) q.succ η.succ Y.succ B.succ F.succ S.succ 0
    unfold P; rw [reached,depth]; omega
  exact pad (Exclusion.cut given (sm.trans (by decide)) post) (by omega)

end Coverage

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
