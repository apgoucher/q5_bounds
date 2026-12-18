import Q5Bounds.Q5.Lower.Frontend.CodeMixedBase

/-! # Dispatch at a fixed index -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

theorem toRefinement (st : Stays Γ b p t q r) (lt : Pf Γ (.mem τ b) 0)
    (co : Pf Γ (coordinateF τ) 0) (act : Pf Γ (used p t τ i) 0)
    (cv : Pf Γ (cover q t z) 256) (c : Pf Γ (consistentF g t r τ s) (2^145))
    (h : Pf Γ (fires g z τ s i y) 0) : Pf Γ (fires g t τ s i y) (2^231) := by
  refine pad (onFire (x:=t) (d:=2^230+140) h ?_) (by decide)
  intro m Δ f j w a mw row tr
  have k : Pf Δ (cover (f q) (f t) (f z)) 256 := carry j cv
  let A := HF.Formula.mem w (f q)
  let B := HF.Formula.mem w (f t)
  have cc := carry j c
  have test := carry j act
  have ct := carry j co
  rw [renCons] at cc
  rw [renUsed] at test
  rw [renCoord] at ct
  have u := st (comp j (plusHyp Δ A)) (f τ) (f i) w (f y) a
    (extra A (carry j lt)) (extra A ct) (extra A test) (get List.mem_cons_self) (extra A row)
  have l := retain (extra A cc) (makeFire u (extra A row) (extra A tr))
  have z := makeFire (w:=w) (x:=f t) (get (d:=0) List.mem_cons_self)
    (extra B row) (extra B tr)
  exact pad (Decide.Graph.casesOr (coverAt k mw) (Order.Compose.small (dep_fire ..)) l z) (by decide)

theorem toImage (off : Pf Γ (Force.N (used p t τ i)) 0)
    (cv : Pf Γ (cover q t z) 256) (h : Pf Γ (fires g z τ s i y) 0) :
    Pf Γ (fires g q τ s i y) (2^231) := by
  refine pad (onFire (x:=q) (d:=350) h ?_) (by decide)
  intro m Δ f j w a mw row tr
  have k : Pf Δ (cover (f q) (f t) (f z)) 256 := carry j cv
  let A := HF.Formula.mem w (f q)
  let B := HF.Formula.mem w (f t)
  have no := carry j off
  rw [Force.N,rename,renUsed] at no
  have l := makeFire (w:=w) (x:=f q) (get (d:=0) List.mem_cons_self)
    (extra A row) (extra A tr)
  have pos := has (Γ:=B :: Δ) (w:=w) (p:=f t) (get List.mem_cons_self) (extra B row)
  have a' := seen (p:=f p) (t:=f t) (τ:=f τ) (i:=f i) (y:=f y) (x:=a)
    (Switch.right pos (by simp only [Switch.orDepth, Table.depHas]; decide))
  have bad := ap (extra B no) a'
  exact pad (Decide.Graph.casesOr (coverAt k mw) (Order.Compose.small (dep_fire (f g) (f q) (f τ) (f s) (f i) (f y))) l
    (Switch.fromFalse bad (Order.Compose.small (dep_fire (f g) (f q) (f τ) (f s) (f i) (f y))))) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
