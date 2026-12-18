import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPacked
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom

/-! # Allocate all four table fields in a common extension

A numerical radius determines a length covering all addresses in the
box. Separation and multiplication then give the modulus factor and
the product. Only after these choices does the proof choose a single
limit above every table field and every register supplied by the caller.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Trail (Small)
open Row.Rejection.Probe.Logic
open Row.Rejection.Probe.Logic.Special
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get ap carry fit room)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.Probe.Logic.Special.Counter.fromLiteral
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingLength
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {q : HF.Formula n}
    {P : HF.Formula 5} {σ : Fin 4 → Fin n} {U B M L l H i s u v R c : Fin n}

structure Registered (Γ : List (HF.Formula n)) (P : HF.Formula 5) : Prop where
  common : Order.closed n (RawSeparate.sepF Finite.multipleTest) ∈ Γ
  product : Order.closed n (RawSeparate.sepF Finite.productTest) ∈ Γ
  filter : Order.closed n (RawSeparate.sepF P) ∈ Γ
  size : depth P ≤ 1000

theorem Registered.map (a : Registered Γ P) (e : Force.extend f Γ Δ) : Registered Δ P :=
  ⟨Values.closedMap e a.common,Values.closedMap e a.product,Values.closedMap e a.filter,a.size⟩

structure Sheet (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (R l M c v : Fin n) : Prop where
  nr : AddSeed.Pf Γ (number R) 0
  nl : AddSeed.Pf Γ (number l) 0
  nm : AddSeed.Pf Γ (number M) 0
  nc : AddSeed.Pf Γ (number c) 0
  nv : AddSeed.Pf Γ (number v) 0
  step : AddSeed.Pf Γ (successor v c) 0
  capacity : Counter.Length Γ R l
  packed : Packed Γ P σ l M v

theorem Sheet.map (a : Sheet Γ P σ R l M c v) (e : Force.extend f Γ Δ) :
    Sheet Δ P (f ∘ σ) (f R) (f l) (f M) (f c) (f v) :=
  ⟨Values.num e a.nr,Values.num e a.nl,Values.num e a.nm,Values.num e a.nc,Values.num e a.nv,
    Values.succMap e a.step,a.capacity.map e,a.packed.map e⟩

theorem allocate (A : Base Γ) (G : Ground Γ U) (ok : Registered Γ P)
    (σ : Fin 4 → Fin n) (nr : AddSeed.Pf Γ (number R) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l M c v, Sheet Δ P (f ∘ σ) (f R) l M c v → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^233)+80000) := by
  refine pad (Counter.chooseLabel (j:=31) (Q:=.bot)
    (d:=max (d+1000) (2^232+2^230)+20000) A (by decide) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ g e h nh tag
  refine Row.Rejection.Probe.Logic.Special.Counter.fromLiteral (A.map e) (Values.num e nr) nh tag ?_
  intro k Θ j y l nl len
  have a := Force.comp e y
  have pay := ok.map a
  refine withPacked (d:=d+1000) (q:=.bot) (A.map a) (G.map a)
    pay.common pay.product pay.filter pay.size (AddSeed.pad nl (by decide)) ((j ∘ g) ∘ σ)
    (of_decide_eq_true rfl) ?_
  intro m' Ξ w i M v nm nv pack
  refine Trail.nextNumber (Q:=.bot) (d:=d) (A.map (Force.comp a i)) nv
    (of_decide_eq_true rfl) ?_
  intro k' Λ r b c nc sc
  have x := Force.comp i b
  have t := Force.comp a x
  have nl₀ := Values.num x nl
  have ready := len.map x
  exact body t (r (w l)) (r M) c (r v) ⟨Values.num t nr,nl₀,
    Values.num b nm,nc,Values.num b nv,sc,ready,pack.map b⟩

structure Window (Γ : List (HF.Formula n)) (L R l M c : Fin n) : Prop where
  nL : AddSeed.Pf Γ (number L) 0
  sr : Small Γ L R (2^230)
  sl : Small Γ L l (2^230)
  sm : Small Γ L M (2^230)
  sc : Small Γ L c (2^230)
  cut : AddSeed.Pf Γ (.mem c L) 0

theorem Window.map (u : Window Γ L R l M c) (e : Force.extend f Γ Δ) :
    Window Δ (f L) (f R) (f l) (f M) (f c) :=
  ⟨Values.num e u.nL,u.sr.map e,u.sl.map e,u.sm.map e,u.sc.map e,Values.carry e u.cut⟩

theorem Sheet.limit (a : Sheet Γ P σ R l M c v) (A : Base Γ)
    (xs : List (Fin n)) (bound : xs.length ≤ 12)
    (num : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (sq : depth q ≤ 2^245)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ L, Window Δ L (f R) (f l) (f M) (f c) →
      (∀ x ∈ xs, Small Δ L (f x) (2^230)) → Pf Δ (rename f q) d) :
    Pf Γ q (d+2^234) := by
  let ys := R :: l :: M :: c :: xs
  have all : ∀ x ∈ ys, AddSeed.Pf Γ (number x) 0 := by
    simp only [ys,List.forall_mem_cons]
    exact ⟨a.nr,a.nl,a.nm,a.nc,num⟩
  refine Trail.above A ys a.nr all (by simp [ys];omega) sq ?_
  intro m Δ f e L nL lt
  have sm (x : Fin n) (h : x ∈ ys) : Small Δ L (f x) (2^230) := by
    have u := Small.mkFrom (A.map e).facts (AddSeed.pad (Values.num e (all x h)) (by decide))
      (AddSeed.pad nL (by decide)) (AddSeed.pad (lt x h) (by decide))
    exact ⟨pad u.num (by decide),pad u.lt (by decide)⟩
  exact body e L ⟨nL,sm R (by simp [ys]),sm l (by simp [ys]),
    sm M (by simp [ys]),sm c (by simp [ys]),lt c (by simp [ys])⟩
    (fun x h => sm x (by simp [ys,h]))

open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP.Witness.Reach.Pure (Mod)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
variable {z a b : Fin n} {k : Nat}

theorem Sheet.located (table : Sheet Γ P σ R l M c v) (A : Base Γ) (hk : k < 31)
    (nz : AddSeed.Pf Γ (number z) 512)
    (na : AddSeed.Pf Γ (number a) 512)
    (nb : AddSeed.Pf Γ (number b) 512)
    (lz : Pf Γ (.mem z R) (2^230)) (la : Pf Γ (.mem a R) (2^230))
    (lb : Pf Γ (.mem b R) (2^230))
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i h r w s u B, Address Δ k i (f z) (f a) (f b) h r w →
        Mod Δ (f M) i s u B → AddSeed.Pf Δ (.mem i (f l)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^231) := by
  refine pad (Counter.chooseLabel (Q:=.bot) (j:=k) (d:=d+2^230+15700)
    A (Nat.le_of_lt hk) (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e h nh label
  refine pad (Counter.locate (k:=k) (d:=2^230+500+d)
    (A.map e) (AddSeed.pad (Values.num e table.nm) (by decide))
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (Values.num e nz) (Values.num e na) (Values.num e nb) ?_) (by omega)
  intro m' Θ g j i r w s u B addr md
  have t := Force.comp e j
  have lz₀ := carry t lz
  have la₀ := carry t la
  have lb₀ := carry t lb
  have cap := (table.capacity.map t).bound (A.map t) addr hk lz₀ la₀ lb₀
  let I := HF.Formula.mem i (g (f l))
  have z' := Force.addContext Θ I
  have out := body (Force.comp t z') i (g h) r w s u B
    (addr.map z') (md.map z') (AddSeed.get List.mem_cons_self)
  exact pad (out.inlineProof cap) (by omega)

theorem Sheet.output {C : SortContext sig} {t : Trail.Stage C m} {f : Fin m → Fin n}
    (table : Sheet Γ P σ R l M c v) (A : Base Γ) (win : Window Γ L R l M c)
    (lim : t.Limit f L) (len : Flag.Register t f 2 l)
    (val : Flag.Register t f 3 c) (factor : Flag.Register t f 4 M) :
    Counter.Output Γ t f L R l M c v :=
  ⟨A,lim,len,val,factor,AddSeed.pad table.nl (by decide),AddSeed.pad table.nm (by decide),
    AddSeed.pad table.nc (by decide),AddSeed.pad win.nL (by decide),win.sc,table.step,table.capacity⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
