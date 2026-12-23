import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftOutput

/-! # Existence of a value at every reassigned index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i T N a z x U L h τ : Fin n}

open Row.Rejection.Term (total totality law outputLive termCases)
open private shiftAtNext shiftAtZero supplyValue from Q5Bounds.Q5.Lower.Frontend.CodeRowShiftOutput
open DecoderArithmetic.Commutative (pred decompose casesF)

private theorem byTerm {j : Fin n} (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (nj : Pf Γ (number j) 0)
    (s : Pf Γ (successor j i) 0) (na : Pf Γ (number a) 0)
    (tag : Pf Γ (tagged 1 a j) 0) :
    Pf Γ (output U T τ h i) (2^232 + 10000) := by
  have y := totality A G paid terms live (pad na (by decide))
  let B := tripleF T.succ a.succ τ.succ 0
  let Δ := B :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ B
  have w := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at w
  have v : Pf Δ B 0 := get List.mem_cons_self
  have l := outputLive w (carry e live) (MP.numMap e (pad na (by decide))) v
  have r := supplyValue (h:=h.succ) 0 l
    (shiftAtNext (i:=i.succ) (a:=a.succ) (T:=T.succ) (τ:=τ.succ) (MP.numMap e nj) (carry e s) (MP.Tag.mapTag e tag) v)
  refine pad (y.exE (p:=B) (q:=output U T τ h i) (e:=9000) ?_
    (room ((Rejection.Term.totalSize ..).le.trans (by decide)))
    (room ((outputSize ..).trans (by decide)))) (by decide)
  rw [outputMap]
  exact r

private theorem atPositive (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (p : Pf Γ (pred i) (2^221)) :
    Pf Γ (output U T τ h i) (2^233) := by
  refine pad (takeBoth (d:=2^232 + 20000) p (of_decide_eq_true rfl)
    ((outputSize ..).trans (by decide)) ?_) (by decide)
  intro Δ e nj s
  rw [outputMap]
  refine withTagOne (A.map e) (pad nj (by decide)) ((outputSize ..).trans (by decide)) ?_
  intro m Θ f g a na tag
  have j := Force.comp e g
  have k := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  rw [outputMap]
  exact byTerm (A.map j) (G.map j) (DecoderArithmetic.Values.closedMap j paid)
    k (carry j live) (MP.numMap g nj) (carry g s) na tag

private theorem values (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (output U T τ h i) (2^233+32) := by
  let E := empty i
  let N := E.imp .bot
  have F := (A.map (Force.addContext Γ (number i))).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have w := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  refine pad (termCases (p:=E) (of_decide_eq_true rfl) (outputSize ..)
    (shiftAtZero (A.map (Force.addContext Γ E)) (extra E head) (get List.mem_cons_self))
    (e:=2^233) ?_) (by decide)
  have p : Pf (N :: Γ) (pred i) (2^221) :=
    pad (ap (extra N w) (get (d:=0) List.mem_cons_self)) (by decide)
  have e := Force.addContext Γ N
  exact atPositive (A.map e) (G.map e) (.tail _ paid) (extra N terms) (extra N live) p

theorem withShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512)
    (sm : depth Q ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (.mem x (f U)) 0 →
      Pf Δ (shiftValue (f T) (f τ) (f h) (f i) x) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^234) := by
  have y := values A G paid terms live head ni
  refine pad (takeBoth (d:=d) y ((outputSize ..).trans (by decide)) sm ?_) (by omega)
  intro Δ e u v
  exact go e 0 u v

theorem useShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512)
    (sm : depth Q ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ a v, Pf Δ (number a) 0 → Pf Δ (tagged 1 a (f i)) 0 →
      Pf Δ (.mem v (f U)) 0 → Pf Δ (shiftValue (f T) (f τ) (f h) (f i) v) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+2^236) := by
  refine pad (withTagOne (d:=d+2^234) A ni (sm.trans (by decide)) ?_) (by omega)
  intro m Δ f e a na tag
  have k := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  refine withShift (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e paid)
    k (carry e live) (carry e head) (MP.numMap e ni) (by rw [depth_rename]; omega) ?_
  intro l Θ g b x u v
  rw [Line.rename_comp]
  exact body (Force.comp e b) (g a) x (MP.numMap b na) (MP.Tag.mapTag b tag) u v

theorem chooseShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n law ∈ Γ) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem τ U) 8192) (head : Pf Γ (.mem h U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (ex (andF (number 0) (andF (tagged 1 0 i.succ)
      (ex (andF (.mem 0 U.succ.succ) (shiftValue T.succ.succ τ.succ.succ
        h.succ.succ i.succ.succ 0)))))) (2^235) := by
  let q := ex (andF (number 0) (andF (tagged 1 0 i.succ)
    (output U.succ T.succ τ.succ h.succ i.succ)))
  have sm : depth q ≤ 2000 := by
    have a := outputSize U.succ T.succ τ.succ h.succ i.succ
    have b := tagOneSize 0 i.succ
    simp only [q,depth_ex,depth_and,DecoderLookup.numberDepth]
    omega
  refine pad (withTagOne (d:=2^234) A ni sm ?_) (by decide)
  intro m Δ f g a na tag
  have k := carry g terms
  rw [Line.rename_comp,SetArithmetic.two_map] at k
  have r := values (A.map g) (G.map g) (DecoderArithmetic.Values.closedMap g paid)
    k (carry g live) (carry g head) (MP.numMap g ni)
  have b : Build Δ (rename f q) Strong.K (2^233+92) := by
    unfold q
    rw [Line.rename_ex]
    apply Build.one (d:=2^233+80) a
    simp only [Line.rename_and,Line.rename_number,tagged,Line.rename_ex,Line.rename_num,
      Line.rename_pair,outputMap]
    exact (done na).and ((done tag).and (done r))
  exact pad (b (fit (by rw [depth_rename]; omega))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
