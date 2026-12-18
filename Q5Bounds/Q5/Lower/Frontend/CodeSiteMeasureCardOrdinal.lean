import Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReceipt
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFixed

/-! # Testing a formula on the children of a checked set

A denial of the formula persists while a forced member is resolved
to a checked child. The formula at the child transfers through forced
equality, so the denial cannot hold.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf K Site T tr checkAt named get ap pad carry comp carryValid)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Power.Recode.Common (Receipt)
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {a b x y z U p k B W M : Fin n} {P : HF.Formula 2} {α : Fin 19 → Fin n}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

attribute [local irreducible] tr memAt checkAt

private theorem resolve (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (nx : Pf Γ (named w x) 512) (ny : Pf Γ (named w y) 512)
    (nu : Pf Γ (named w U) 512) (eq : Pf Γ (eqAt w p x y) 512)
    (sz : depth P ≤ 100) (yes : Pf Γ (tr w p (two y U) P) d) :
    Pf Γ (tr w p (two x U) P) (max (32*T+5000) d + 1) := by
  have rel : Force.Related Γ w p (two x U) (two y U) (2^249) := by
    apply Force.Congruence.relate A.congruence (pad v (by decide))
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad nx (by decide)
      · exact pad nu (by decide)
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad ny (by decide)
      · exact pad nu (by decide)
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
      · exact pad eq (by decide)
      · exact pad (ap (A.here.refl p U) v) (by decide)
  have law := rel.flip.transfer A.order A.congruence le_rfl
    (pad v (by decide)) (sz.trans (by decide))
  exact pad (ap law yes) (by unfold T; omega)

private theorem stable (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (sz : depth P ≤ 100) (h : Pf Γ (tr w p (two x U) (Force.N (Force.N P))) d) :
    Pf Γ (tr w p (two x U) P) (d+2*T) := by
  have i := Force.addContext Γ (tr w p (two x U) (Force.N (Force.N P)))
  have r := Force.stable (w:=w) (p:=p) (σ:=two x U) (A.map i).order
    (pad (carryValid i v) (by decide)) (sz.trans (by decide)) (get List.mem_cons_self)
  exact pad (r.inlineProof h) (by unfold T; omega)

private theorem read (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (v : Pf Γ (Force.valid w p) 512) (ny : Pf Γ (named w y) 512)
    (nx : Pf Γ (named w x) 512) (nu : Pf Γ (named w U) 512)
    (ck : Pf Γ (checkAt k a) 512) (act : Pf Γ (Atoms.EqLogic.active w p y k) 512)
    (eq : Pf Γ (eqAt w p x y) 512) (sz : depth P ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt (f y) b) 24 →
      Pf Δ (tr (w.map f) (f p) (two (f y) (f U)) P) d) :
    Pf Γ (tr w p (two x U) P) (max (32*T+5000) d + 3000) := by
  let D := checkAt k a :: Γ
  have e := Force.addContext Γ (checkAt k a)
  have h : Pf D (tr w p (two y U) P) (max 1360 d + 48) := by
    have room : price (tr w p (two y U) P) + 64 ≤ K := by
      have hh : depth (tr w p (two y U) P) ≤ 86+4*depth P := by
        unfold tr
        exact Line.Ground.depth_bound ..
      unfold price K
      omega
    refine HeadForcing.readCheck (z:=k) (B:=a) (y:=y) (p:=p) (w:=w) (E.map e)
      (get List.mem_cons_self) (Order.extra _ act) room ?_
    intro m Δ f i b mem checked
    have s := go (comp e i) b mem checked
    rw [tr,Line.Ground.renameTranslate,SetArithmetic.two_map]
    unfold tr at s
    exact s
  exact pad (resolve A v nx ny nu eq sz (h.inlineProof ck)) (by omega)

theorem onMember (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (C : Decide.NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (nx : Pf Γ (named w x) 512)
    (nk : Pf Γ (named w k) 512) (nu : Pf Γ (named w U) 512)
    (ck : Pf Γ (checkAt k a) 512) (mx : Pf Γ (memAt w p x k) 512)
    (sz : depth P ≤ 100)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q b y, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (named (w.map f) y) 512 →
      Pf Δ (.mem b (f a)) 24 → Pf Δ (checkAt y b) 24 →
      Pf Δ (tr (w.map f) q (two y (f U)) P) d) :
    Pf Γ (tr w p (two x U) P) (max (33*T) d + 8*T) := by
  refine pad (stable (d:=max (33*T) d+6*T) A v sz ?_) (by omega)
  unfold Force.N
  refine pad (Decide.belowI (a:=P.imp .bot) (b:=.bot) (d:=max (33*T) d+5*T)
    (by simp only [depth]; unfold Force.B; omega) ?_) (by unfold T; omega)
  intro l Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  unfold tr
  refine pad (Foundation.witness (k:=max (33*T) d+4*T+10000)
    (Foundation.carryMem i mx) vq qp ?_) (by unfold T; omega)
  intro r Θ g j s y vs sq act eq
  have h := comp i j
  have ny := C h s (g (f k)) y vs (carry h nk) act
  have a := Force.addContext Θ (named (w.map (g ∘ f)) y)
  have u := comp h a
  have actual : Pf (named (w.map (g ∘ f)) y :: Θ)
      (tr (w.map (g ∘ f)) s (two (g (f x)) (g (f U))) P) (max (32*T+5000) d + 3000) := by
    have ck' := Decide.carryCheck u ck
    have vs' := carryValid a vs
    refine read (P:=P) (p:=s) (y:=y) (d:=d) (A.map u) (E.map u) vs' (get List.mem_cons_self)
      (carry u nx) (carry u nu) ck'
      (Order.extra _ act) (Order.extra _ eq) sz ?_
    intro m Λ b t c mem check
    have ny' : Pf (named (w.map (g ∘ f)) y :: Θ) (named (w.map (g ∘ f)) y) 512 :=
      get List.mem_cons_self
    exact go (comp u t) (b s) c (b y) (carryValid (comp a t) vs) (carry t ny') mem check
  have denial := Force.carryTr j no
  rw [SetArithmetic.two_map] at denial
  have result := Force.mp (a:=P) (b:=.bot) (e:=max (33*T) d+4*T+5000)
    (by simp only [depth]; unfold Force.B; omega) denial (pad vs (by unfold T; omega))
    (pad sq (by unfold T; omega)) (pad (actual.inlineProof ny) (by unfold T Decide.H; omega))
  unfold tr at result
  exact pad result (by unfold T; omega)

/-! ## Ordinality of the check -/

open Superhuge (subset)
open Order.Compose (ordinalDown renOrd ordOfReg)
open Decide (carryCheck)
open Measure.Seed.Support (checkMember)

private theorem subsetAt (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nx : Pf Γ (named w x) 512) (nk : Pf Γ (named w k) 512)
    (cx : Pf Γ (checkAt x b) 24) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) (small : Pf Γ (.mem b a) 24) :
    Pf Γ (tr w p (two x k) (subset 0 1)) (42*T) := by
  unfold subset
  refine pad (Decide.forallI (d:=41*T+10) (by decide) ?_) (by decide)
  intro m Δ f i y ny
  refine Decide.belowI (d:=41*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have cx' := carryCheck u cx
  have ny' := carry j ny
  rw [show (HF.Formula.mem 0 (Fin.succ (1 : Fin 2)) : HF.Formula 3) =
    rename (two 0 2) (.mem 0 1) from rfl, Force.trRename,SetArithmetic.two_map]
  refine pad (onMember (d:=2*T) (P:=.mem 0 1) (x:=g y) (k:=g (f x)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq ny' (carry u nx)
    (carry u nk) (pad cx' (by decide)) h (by decide) ?_) (by decide)
  intro r Λ ψ j' t c z vt _ cb cz
  have all := comp u j'
  have B := D.map all
  have o := carry all ord
  rw [renOrd] at o
  have ca := Order.Compose.trans o (carry all small) cb
  have ck' := carryCheck all ck
  rw [atomicAt]
  have m₀ := checkMember (p:=t) (A.map all) B.basis.ords.ground.equality B.basis.pair B.zero
    B.basis.unique (pad vt (by decide)) ca cz ck'
  exact pad m₀ (by decide)

private theorem fromChildren (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nk : Pf Γ (named w k) 512) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) (U : Fin n) :
    Pf Γ (tr w p (two k U) (transitiveFormula 0)) (51*T) := by
  unfold transitiveFormula
  refine pad (Decide.forallI (d:=50*T+10) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=50*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have ck' := carryCheck u ck
  rw [show (HF.Formula.all (.imp (.mem 0 1) (.mem 0 (0 : Fin 2).succ.succ)) : HF.Formula 3) =
    rename (two 0 1) (subset 0 1) from rfl,Force.trRename,SetArithmetic.two_map]
  refine onMember (d:=42*T) (P:=subset 0 1) (x:=g x) (k:=g (f k)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq (carry j nx) (carry u nk)
    (carry u nk) ck' h (by decide) ?_
  intro r Λ ψ j' t b y _ ny ba cy
  have all := comp u j'
  have o := carry all ord
  rw [renOrd] at o
  have ck'' := carryCheck all ck
  exact subsetAt (p:=t) (D.map all) (A.map all) (C.map all) ny (carry all nk)
    cy ck'' o ba

private theorem allTransitive (D : Receipt Γ)
    (A : Foundation.Data Γ w) (C : Decide.NameClosure Γ w)
    (nk : Pf Γ (named w k) 512) (ck : Pf Γ (checkAt k a) 512)
    (ord : Pf Γ (ordinalFormula a) 256) :
    Pf Γ (tr w p (two k k) (.all (.imp (.mem 0 1) (transitiveFormula 0)))) (60*T) := by
  refine pad (Decide.forallI (d:=59*T+10) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=59*T) (by decide) ?_
  intro l Θ g j q vq _ h
  have u := comp i j
  rw [atomicAt] at h
  have ck' := carryCheck u ck
  rw [show transitiveFormula (0 : Fin 3) =
    rename (two 0 1) (transitiveFormula 0) from rfl,Force.trRename,SetArithmetic.two_map]
  refine onMember (d:=51*T) (P:=transitiveFormula 0) (x:=g x) (k:=g (f k)) (U:=g (f k))
    (A.map u) (D.basis.ords.ground.equality.map u) (C.map u) vq (carry j nx) (carry u nk)
    (carry u nk) ck' h (by decide) ?_
  intro r Λ ψ j' t b y _ ny ba cy
  have all := comp u j'
  have o := carry all ord
  rw [renOrd] at o
  have ob := ordinalDown o ba
  exact fromChildren (p:=t) (k:=y) (a:=b) (D.map all) (A.map all) (C.map all)
    ny (pad cy (by decide)) (pad ob (by decide)) (ψ (g (f k)))

theorem paid (ps : List (HF.Formula 5)) :
    Power.Recode.Common.Paid (Funded.inputs ps) :=
  ⟨Funded.checkPaid,Funded.normalPaid,Funded.historyPaid,Funded.checkLowPaid⟩

variable {ρ : Fin 7 → Fin n} {ps : List (HF.Formula 5)}

theorem transitiveAt {r : Nat} (σ : Fin r → Fin n) (j : Fin r)
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α B W M)
    (nk : Pf Γ (named (targetSite α) (σ j)) 512)
    (ck : Pf Γ (checkAt (σ j) a) 512)
    (ord : Pf Γ (ordinalFormula a) 512) :
    Pf Γ (tr (targetSite α) p σ (transitiveFormula j)) (51*T) := by
  rw [show transitiveFormula j = rename (two j j) (transitiveFormula 0) from rfl,
    Force.trRename,SetArithmetic.two_map]
  exact fromChildren (p:=p) (Power.Recode.Common.receipt (paid ps) e)
    (basis e) un.closure nk ck ord (σ j)

theorem ordinalAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (nk : Pf Γ (named (targetSite α) (ρ 1)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinalFormula 1)) (62*T) := by
  have D := Power.Recode.Common.receipt (paid ps) e
  have o := pad (ordOfReg un.data.low.reg) (show 48 ≤ 512 by decide)
  have t := fromChildren (p:=α 13) D (basis e) un.closure nk ck o (ρ 1)
  have s := allTransitive (p:=α 13) D (basis e) un.closure nk ck
    (pad (ordOfReg un.data.low.reg) (by decide))
  rw [show ordinalFormula (1 : Fin 7) = rename (two 1 1) (ordinalFormula 0) from rfl,
    Force.trRename,SetArithmetic.two_map]
  unfold ordinalFormula
  let q := Force.valid (targetSite α) (α 13)
  have i := Force.addContext Γ q
  have v : Pf (q :: Γ) q 512 := get List.mem_cons_self
  refine pad (Deriv.inlineProof (v:=q) (d:=61*T) ?_ (Measure.Pinned.validAt e)) (by decide)
  exact pad (Decide.both (d:=60*T) (w:=targetSite α) ((basis e).map i).order v
    (by decide) (by decide) (pad (Order.extra q t) (by decide)) (Order.extra q s)) (by decide)

/-! ## The set of numbers below the check -/

open Decide
open Measure.Seed.Support (checkMember)
open private FamilyName.members from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankOmegaRules
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def numbersBelow (k : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 k.succ) (.all (Superhuge.both (.mem 0 1) (number 0))))

private def row : HF.Formula 2 := andF (.mem 0 1) FamilyName.allMembers

private theorem atCheck (e : Force.extend α (expanded (target (site Ω))) Γ)
    (D : Receipt Γ) (u : Universe Γ α B W M)
    (ck : Pf Γ (checkAt k (α 6)) 512)
    (live : Inside Γ (targetSite α) (α 12) x (2^245))
    (cx : Pf Γ (checkAt x W) (2^245)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => k) (numbersBelow (0 : Fin 1))) (67*T) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have j := Force.addContext Γ (checkAt x W)
  have b := comp e j
  have h := comp (Select.headExtension (setupTheory Λ)) b
  have r₀ := setupChecks (collectionInputs (Operation.base Ξ)) (setupFamily Λ)
  have r : FamilyRules (checkAt x W :: Γ) (targetSite α) x W :=
    ⟨(setupGround Λ).map h,r₀.map h,Order.extra _ u.data.nums,get List.mem_cons_self⟩
  have facts : Numericity.Facts (checkAt x W :: Γ) (targetSite α) := (setupNumbers r₀).map h
  change Pf Γ (tr _ _ _ (ex row)) _
  refine pad (Deriv.inlineProof (v:=checkAt x W) (d:=2^250+160000) ?_ cx) (by decide)
  refine pad (belowI (a:=.all (Force.N row)) (b:=.bot) (d:=2^250+151000)
    (by decide +kernel) ?_) (by decide)
  intro m Δ f i t vt _ no
  have A := (facts.map i).data
  have all := comp j i
  have l := live.map all
  have nums := FamilyName.members (facts.map i) (r.map i) l.live vt (f k)
  have F := D.map all
  have mem := checkMember A F.basis.ords.ground.equality F.basis.pair F.zero F.basis.unique
    (pad vt (by decide)) (carry all u.data.small) (carryCheck all cx) (carryCheck all ck)
  have y : Pf Δ (tr ((targetSite α).map f) t (env (f x) (f k)) row) (2^250+150000) := by
    unfold row
    refine pad (Decide.both (d:=2^250+120000) A.order vt (by decide +kernel)
      (by decide +kernel) ?_ nums) (by decide)
    rw [atomicAt]
    exact pad mem (by decide)
  have test := Force.allE (x:=f x) (u:=Force.N row) (by decide +kernel) no l.live
  have bad := Force.mp (a:=row) (b:=.bot) (e:=2^250+150000) (by decide +kernel)
    test (pad vt (by decide)) (pad (Force.self A.order (pad vt (by decide))) (by decide)) y
  unfold tr at bad ⊢
  exact pad bad (by decide)

theorem numbersAt (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (u : Universe Γ α (ρ 0) W M) (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (numbersBelow 1)) (68*T) := by
  rw [show numbersBelow (1 : Fin 7) =
    rename (fun _ => 1) (numbersBelow (0 : Fin 1)) from rfl,Force.trRename]
  have s := lowTr (a:=numbersBelow (0 : Fin 1)) (targetSite α) (α 13)
    (ρ ∘ (fun _ => 1)) (by decide +kernel)
  have D := Power.Recode.Common.receipt (paid ps) e
  refine pad (withOmega (d:=67*T) Funded.numerals e u (by unfold price K; omega) ?_) (by decide)
  intro m Δ f i C l wc
  rw [tr,Line.Ground.renameTranslate]
  have c := carryCheck i ck
  have h := atCheck (comp e i) (D.map i) (u.map i) c l wc
  unfold tr at h
  exact h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
