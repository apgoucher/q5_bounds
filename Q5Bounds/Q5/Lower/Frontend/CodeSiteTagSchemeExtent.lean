import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLength
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAddress
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead

/-! # Fitting the nested schema keys into the ordinary address box

An outer validity key is n. A transfer key is J(k,J(n,d)), where k is
0 or 1. A common maximum of r and J(31,J(r,r)) handles both cases.
We choose it prior to the construction of the table and independently
of all the registers at which the scanner will later test its entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Counter (chooseLabel join insidePair literalLess)
open DecoderArithmetic
open DecoderArithmetic.Unpair (before)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {R : Fin n}

structure Extent (Γ : List (HF.Formula n)) (r R : Fin n) : Prop where
  nr : AddSeed.Pf Γ (number r) 0
  nR : AddSeed.Pf Γ (number R) 0
  sr : AddSeed.Pf Γ (before r R) (2^225)
  nested : ∃ t p z, AddSeed.Pf Γ (numeralF t 31) 0 ∧ AddSeed.Pf Γ (pairF r r p) 0 ∧
    AddSeed.Pf Γ (pairF t p z) 0 ∧ AddSeed.Pf Γ (number z) 0 ∧ AddSeed.Pf Γ (before z R) (2^225)

private theorem beforeMap (e : Force.extend f Γ Δ) (p : AddSeed.Pf Γ (before x y) d) :
    AddSeed.Pf Δ (before (f x) (f y)) d := by
  have h := Values.carry e p
  rw [before,Line.rename_or,rename,rename] at h
  exact h

theorem Extent.map (h : Extent Γ r R) (e : Force.extend f Γ Δ) :
    Extent Δ (f r) (f R) := by
  obtain ⟨t,p,z,a,j,b,nz,le⟩ := h.nested
  have a' := Values.carry e a
  have j' := Values.carry e j
  have b' := Values.carry e b
  rw [Line.rename_num] at a'
  rw [Line.rename_pair] at j' b'
  exact ⟨Values.num e h.nr,Values.num e h.nR,beforeMap e h.sr,
    f t,f p,f z,a',j',b',Values.num e nz,beforeMap e le⟩

theorem withExtent (A : Base Γ) (nr : AddSeed.Pf Γ (number r) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, Extent Δ (f r) R → Pf Δ .bot d) :
    Pf Γ .bot (d+70000) := by
  refine pad (chooseLabel (j:=31) (Q:=.bot) (d:=d+19000)
    A (by decide) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ g e t nt lit
  have nr' := AddSeed.pad (e:=512) (Values.num e nr) (by decide)
  refine pad (join (d:=d+15300) (A.map e) nr' nr' ?_) (by omega)
  intro Θ j np pair
  have a := Force.comp e j
  refine join (d:=d+12000) (A.map a) (AddSeed.pad (Values.num j nt) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro Ξ i nz tag
  have b := Force.comp a i
  have cr := Values.num b nr
  let xs := [Fin.succ (Fin.succ (g r)),0]
  have nums : ∀ x ∈ xs, AddSeed.Pf Ξ (number x) 0 := by
    simp only [xs,List.forall_mem_cons]
    exact ⟨cr,nz,fun _ h => by cases h⟩
  refine Trail.maximum (Q:=.bot) (d:=d) (A.map b) xs nz nums (of_decide_eq_true rfl) ?_
  intro Φ o R nR hi
  have le (x) (h : x ∈ xs) : AddSeed.Pf Φ (before x R) (2^225) :=
    AddSeed.pad (hi x h) (by change 2^223*2+4 ≤ 2^225;decide)
  have l := Values.carry (Force.comp j (Force.comp i o)) lit
  have p := Values.carry (Force.comp i o) pair
  have q := Values.carry o tag
  rw [Line.rename_num] at l
  rw [Line.rename_pair] at p q
  exact use (Force.comp b o) R ⟨Values.num (Force.comp b o) nr,nR,le _ (by simp [xs]),
    t.succ.succ,Fin.succ 0,0,l,p,q,Values.num o nz,le _ (by simp [xs])⟩

private theorem liftLt (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (h : Pf Γ (.mem a x) d) (le : AddSeed.Pf Γ (before x y) (2^225)) :
    Pf Γ (.mem a y) (d+2^226) := by
  let L := HF.Formula.mem a x
  have i := Force.addContext Γ L
  have t := MP.Strict.strictWeak (x := a) (e:=0) (A.map i).facts
    (AddSeed.pad (Values.num i nx) (by decide)) (AddSeed.pad (Values.num i ny) (by decide))
    (AddSeed.get List.mem_cons_self) (AddSeed.extra L le)
  exact pad ((t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof h) (by omega)

theorem Extent.plain (cap : Extent Γ r R) (A : Base Γ) (lt : Pf Γ (.mem a r) d) :
    Pf Γ (.mem a R) (d+2^226) := liftLt A cap.nr cap.nR lt cap.sr

theorem Extent.key {j : Nat} (cap : Extent Γ r R) (A : Base Γ) (hj : j < 31)
    (lab : Pf Γ (numeralF h j) 24) (outer : Pf Γ (pairF h w i) 24)
    (inner : Pf Γ (pairF x y w) 24)
    (lx : Pf Γ (.mem x r) d) (ly : Pf Γ (.mem y r) d) :
    Pf Γ (.mem i R) (max d (2^225)+2^227) := by
  obtain ⟨t,p,z,a,g,b,nz,le⟩ := cap.nested
  let N := numeralF h j
  have B := A.map (Force.addContext Γ N)
  have lt := literalLess (x:=h) B hj (by decide)
    (AddSeed.get List.mem_cons_self) (AddSeed.extra N (AddSeed.pad a (by decide)))
  have l := (lt.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lab
  have u := insidePair A inner g lx ly
  exact pad (liftLt A nz cap.nR (insidePair A outer b l u) le) (by omega)

/-! # Decoding and refuting the requested row -/

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MP.Witness.Reach.Pure (Mod Div)
open SetArithmetic (Slots)
open MatrixEval (E)
open Probe.Logic.Special.Counter
open Flag.Read (Reg)
open Trail (Stage Fits)
open DecoderArithmetic.Values (num)
variable {B : SortContext sig} {st : Stage B m} {ρ : Fin m → Fin n}
  {α β γ : E} {c X Y : Fin n}

theorem readEntry (A : Base Γ) (table : Table Γ U T D l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots ρ st.reg 2 l) (rc : Reg st.slots ρ st.reg 3 c)
    (rm : Reg st.slots ρ st.reg 4 M)
    (dz : Coordinate Γ st ρ α z) (aa : Coordinate Γ st ρ β x) (bb : Coordinate Γ st ρ γ y)
    (src : Pf Γ (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (row form U T D z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view ρ (.lt (Probe.Logic.Special.Counter.location j α β γ) (.var 2))
  let R := st.view ρ (.ex 11 (Probe.Logic.Special.Counter.payload (divisor (Probe.Logic.Special.Counter.location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read (form:=form) (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=ρ) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := rowSize form U T D z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (row form U T D z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

theorem fromRow (A : Base Γ) (tab : Table Γ U T D l M v)
    (step : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (rl : Flag.Register st ρ 2 l) (rc : Flag.Register st ρ 3 c)
    (rm : Flag.Register st ρ 4 M)
    (cw : Input Γ st ρ α z) (ca : Input Γ st ρ β x) (cb : Input Γ st ρ γ y)
    (sm : depth (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf (st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ) :: Γ)
       (row form U T D z x y) (2^232+25000) := by
  let H := st.view ρ (MatrixEval.Table.row (if form then 1 else 0) α β γ)
  let F := row form U T D z x y
  let N := F.imp .bot
  have i := Force.comp (Force.addContext Γ H) (Force.addContext (H :: Γ) N)
  have bad : Pf (N::H::Γ) .bot (2^232+24000) := by
    refine pad (chooseLabel (Q:=.bot) (j:=if form then 1 else 0)
      (d:=2^232+15500) (A.map i) (by split <;> decide) (of_decide_eq_true rfl) ?_)
      (by split <;> decide)
    intro u Δ g e label nl tag
    let j := Force.comp i e
    change Pf Δ .bot _
    refine pad (locate (k:=if form then 1 else 0) (d:=2^232+2) (A.map j)
      (AddSeed.pad (num j nm) (by decide)) (AddSeed.pad nl (by decide)) (AddSeed.pad tag (by decide))
      (num j cw.nat) (num j ca.nat) (num j cb.nat) ?_) (by decide)
    intro u' Θ o k idx r w₀ s X Y addr md
    let tr := Force.comp e k
    let ex := Force.comp i tr
    have has := carry tr (get (Γ:=N::H::Γ) (p:=H) (d:=0) (.tail _ List.mem_cons_self))
    have no := carry tr (get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold H Stage.view at has
    rw [Line.rename_comp] at has
    unfold N F at no
    rw [rename,rowMap,rename] at no
    have ht := readEntry (form:=form) (A.map ex) (tab.map ex)
      (DecoderArithmetic.Values.succMap ex step) addr md
      (rl.map (o ∘ g)) (rc.map (o ∘ g)) (rm.map (o ∘ g))
      (cw.point ex) (ca.point ex) (cb.point ex) has
      (by rw [Stage.view,depth_rename] at sm ⊢; exact sm)
    exact pad (ap no ht) (by decide)
  have s : depth F ≤ 203 := rowSize ..
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,N,depth]
  omega

theorem literal {j : Nat} (nx : AddSeed.Pf Γ (number x) 0)
    (lit : AddSeed.Pf Γ (numeralF x j) 0) (hj : j ≤ 1) :
    Input Γ st ρ (.lit j) x := by
  refine ⟨AddSeed.pad nx (by decide),?_⟩
  intro m Δ f i
  have p := DecoderArithmetic.Values.carry i lit
  rw [Line.rename_num] at p
  exact Coordinate.lit (p.enlarge (by decide) (by decide)) hj

theorem miss (A : Base Γ) (tab : Table Γ U T D l M v)
    (step : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (rl : Flag.Register st ρ 2 l) (rc : Flag.Register st ρ 3 c)
    (rm : Flag.Register st ρ 4 M) (rx : Flag.Register st ρ 10 x)
    (nx : AddSeed.Pf Γ (number x) 0) (live : Pf Γ (.mem s U) 0)
    (no : Pf Γ ((sat U D x s).imp .bot) 0) :
    Fits Γ (st.view ρ (.neg (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0)))) (2^233) := by
  let P := st.view ρ (MatrixEval.Table.row 1 (.lit 0) (.var 10) (.lit 0))
  change Fits Γ (P.imp .bot) _
  intro size
  rw [depth] at size
  have bad : Pf (P::Γ) .bot (2^232+27000) := by
    let i := Force.addContext Γ P
    refine pad (chooseLabel (j:=0) (Q:=.bot) (d:=2^232+25500)
      (A.map i) (by decide) (of_decide_eq_true rfl) ?_) (by decide)
    intro u Δ g e z nz ez
    have j := Force.comp i e
    have got := carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P Stage.view at got
    rw [Line.rename_comp] at got
    have arg : Input Δ st (g ∘ ρ) (.var 10) (g x) :=
      Input.reg (.reg (rx.map g) (AddSeed.pad (num j nx) (by decide))) (by decide)
    have raw := fromRow (form:=true) (A.map j) (tab.map j)
      (DecoderArithmetic.Values.succMap j step) (num j nm)
      (rl.map g) (rc.map g) (rm.map g) (literal nz ez (by decide)) arg
      (literal nz ez (by decide)) (by
        have hp : depth P ≤ 2^245 := by omega
        unfold P Stage.view at hp
        rw [depth_rename] at hp
        rw [Stage.view,depth_rename]; exact hp)
    have v : Pf Δ (valid (g U) (g D) (g x)) (2^232+25000) := raw.inlineProof got
    have h := (v.allE (g s)).enlarge (max_le le_rfl
      (fit ((validSize ..).le.trans (by decide)))) le_rfl
    rw [rename,rename,satMap] at h
    have denied := carry j no
    rw [rename,satMap,rename] at denied
    exact pad (ap denied (ap h (carry j live))) (by decide)
  exact bad.impI.enlarge (max_le le_rfl (by unfold price Strong.K;rw [depth];omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
