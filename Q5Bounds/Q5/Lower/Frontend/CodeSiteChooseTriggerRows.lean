import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate

/-! # Sending late and early firings to a common test

The early case sends an original row into the head via the image restriction.
The late case inserts a new guard into the current mixed restriction.
The boundary itself is a limit stage, hence never a coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Five.currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

open private Response.sendLate from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate

variable {o : Fin n}
private theorem Response.high (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem η τ) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (src : Pf Γ (hasF y τ i x a) 0) (run : Pf Γ (tripleF g τ r a) 24) :
    Pf Γ (fires g t τ r i x) (2^227) := by
  let R := raw y
  let I := HF.Formula.mem i τ
  let X' := inLevelF x τ
  let A := inLevelF a τ
  have hy := rawOfMember z.data.target z.hy
  have b := typeAtHas (z.stage.ground.equality.push R) (y:=y)
    ⟨get List.mem_cons_self,hy.size⟩ (extra R src)
  have q := b.right
  have l := Force.comp (Joint.push (R :: Γ) I) (Force.comp (Joint.push _ X') (Joint.push _ A))
  have u := Force.comp (Joint.push Γ R) l
  have c := z.map u
  have goal : Pf (A :: X' :: I :: R :: Γ) (fires g C τ r i x) (2^226+4000) := by
    have reg := regularAt co
    refine c.stage.lower (η:=τ) (d:=2^226) (pad (extra A (extra X' (extra I (extra R reg)))) (by decide))
      (pad (carry u lt) (by decide)) (Order.Compose.small (dep_fire ..)) ?_
    intro m Δ j ext T K low
    have jj := Force.comp u ext
    have a' := carry jj test
    rw [renTest] at a'
    rw [renFire]
    exact Response.sendLate (z.map jj) (TriggerBasis.map scope jj) K low (carry jj later) a'
      (i:=j i) (x:=j x) (a:=j a)
      (carry ext (get (u:=I) (.tail _ (.tail _ List.mem_cons_self))))
      (Rank.carryIn ext (get (u:=X') (.tail _ List.mem_cons_self)))
      (Rank.carryIn ext (get (u:=A) List.mem_cons_self)) (carry jj src) (carry jj run)
  have n := (goal.inlineProof (extra X' (extra I q.right.right.pf))).inlineProof (extra I q.right.left.pf)
  have m := (n.inlineProof q.left.pf).inlineProof hy.pf
  exact pad (Joint.retain (evalAt z.main lt co test) m) (by decide)

private theorem Response.early (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (earlier : Pf Γ (.mem τ η) 0) (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (hw : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24)
    (run : Pf Γ (tripleF g τ r a) 24) : Pf Γ (fires g t τ r i x) (2^149) := by
  let R := raw y
  have hy := rawOfMember z.data.target z.hy
  have v := Joint.earlyRow (z.bottom.frame.map (Joint.push Γ R)) (x:=y) (w:=w)
    ⟨get List.mem_cons_self,hy.size⟩ (extra R earlier)
    (j:=i) (y:=x) (b:=a) ⟨extra R row,of_decide_eq_true rfl⟩ (extra R hw)
  have q := (Hit.mk z.low (Order.Compose.small (dep_cut ..))).put
    (pad hw (show 24 ≤ 203 + (2^148+306) by decide)) (v.inlineProof hy.pf)
  exact pad (Joint.retain (evalAt z.base lt co test) (Joint.makeFire q row run)) (by decide)

private theorem clash (E : EqEnv Γ) (lim : Pf Γ (rename (fun _ => η) limitStage) 512)
    (co : Pf Γ (coordinateF τ) 0) (eq : Pf Γ (.eq τ η) 0) :
    Pf Γ .bot 20000 := by
  have z : depth limitStage ≤ 1024 := of_decide_eq_true rfl
  have b := E.substitute limitStage (z.trans (by decide)) (fun _ => η) (fun _ => τ)
    (fun _ => E.symm eq)
  have a := Hit.mk co (Order.Compose.small (dep_coord ..))
  rw [coordinateF,Line.rename_and] at a
  exact pad (ap a.right.pf (ap b lim)) (by omega)

private theorem Response.sendRow (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0)
    (hw : Pf Γ (.mem w y) 24) (row : Pf Γ (rowF w τ i x a) 24)
    (run : Pf Γ (tripleF g τ r a) 24) : Pf Γ (fires g t τ r i x) (2^228) := by
  let P := HF.Formula.mem τ η
  let R := HF.Formula.mem η τ
  let E := HF.Formula.eq τ η
  let O := orF R E
  have a₀ := z.data.laws.compare (pad (ordOfReg (regularAt co)) (by decide))
    (pad (ordOfReg z.bottom.frame.reg) (by decide))
  have l : Hit Γ (orF P O) (2^110+54) := ⟨a₀,of_decide_eq_true rfl⟩
  have h : Hit (O :: Γ) (orF R E) 0 := ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have j := Force.comp (Joint.push Γ O) (Joint.push _ R)
  have v := Force.comp j (Joint.push _ (hasF y τ i x a))
  have x₁ := (z.map (Joint.push Γ P)).early (w:=w) (i:=i) (x:=x) (a:=a)
    (extra P lt) (extra P co) (get List.mem_cons_self) (extra P test)
    (extra P hw) (extra P row) (extra P run)
  let S := hasF y τ i x a
  let W := rowF w τ i x a
  have src := (contain (w:=w) (τ:=τ) (i:=i) (x:=x) (b:=a)
    (extra W hw) (get List.mem_cons_self)).inlineProof row
  have x₂ := (z.map v).high (i:=i) (x:=x) (a:=a) (TriggerBasis.map scope v)
    (carry v lt) (extra S (extra R (extra O co))) (get (.tail _ List.mem_cons_self))
    (extra S (extra R (extra O test))) (get List.mem_cons_self) (carry v run)
  have bad := clash ((z.stage.ground.equality.push O).push E) (extra E (extra O z.lim))
    (extra E (extra O co)) (get List.mem_cons_self)
  have sm := Order.Compose.small (dep_fire g t τ r i x)
  have x₃ := Greatest.Permutation.Switch.fromFalse bad sm
  exact pad (Decide.Graph.casesOr l sm x₁
    (Decide.Graph.casesOr h sm (x₂.inlineProof (extra R (extra O src))) x₃)) (by decide)

theorem Response.sendsOf (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerBasis Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) := by
  apply Joint.sendByRows
  intro m Δ j l i x w a hw row run
  have coord := carry l co
  have h := carry l test
  rw [renCoord] at coord
  rw [renTest] at h
  exact (z.map l).sendRow (TriggerBasis.map scope l) (carry l lt) coord h hw row run

theorem Response.sendsAt (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : TriggerInputs Ω Γ o)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) :=
  z.sendsOf (TriggerInputs.basis scope) lt co test

theorem Response.sends (z : Response Γ g s B D η δ X V M H e p y b ρ U t C)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (lt : Pf Γ (.mem τ ρ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g t τ r) 0) :
    Joint.Sends Γ g τ r y t (max (2^228) 24+96) :=
  z.sendsAt (TriggerInputs.fromScope scope) lt co test

private theorem sendCons (sent : Joint.Sends Γ g τ r y t (max (2^228) 24+96))
    (sliced : Hit Γ (cutF y ρ Y) 24) (v : Pf Γ (consistentF g t C τ r) 80) :
    Pf Γ (consistentF g t Y τ r) (2^229) := by
  let P := fires g.succ.succ Y.succ.succ τ.succ.succ r.succ.succ 1 0
  let j := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := Force.comp j (Joint.push _ P)
  have x := includedFire (sliced.shiftCut k) (g:=g.succ.succ) (r:=r.succ.succ)
    (c:=τ.succ.succ) (j:=1) (y:=0) (get List.mem_cons_self)
  have w := Joint.Sends.applyAt (sent.map k) x
  have u := (Hit.mk v (Order.Compose.small (dep_con ..))).fresh.fresh.left
  exact pad (((done u.pf).leftRight (done w).imp).all.all (Order.Compose.small (dep_con ..))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
