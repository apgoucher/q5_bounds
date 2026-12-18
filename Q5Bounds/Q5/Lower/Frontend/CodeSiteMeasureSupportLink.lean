import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportFixed
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureThreeSend

/-! # Graph links modulo forced equality on either side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get pad comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Collection.Cross (Run ReadyRooms Down Up)
variable {h l r : Nat} {G X Y Z : Fin n} {P : HF.Formula 3}
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

structure Tools (ps : List (HF.Formula 5)) : Prop where
  run : Run
  rooms : ReadyRooms (Funded.inputs ps)
  paid : Collection.Payment (Funded.inputs ps)

structure Link (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S p a b : Fin n) (h : Nat) : Prop where
  live : Pf Γ (named (targetSite α) a) T
  image : Pf Γ (named (targetSite α) b) T
  reps : ∃ x y, Pf Γ (named (targetSite α) x) T ∧ Pf Γ (named (targetSite α) y) T ∧
    Pf Γ (.mem x S) T ∧ Pf Γ (entry (α 5) x y) T ∧
    Pf Γ (eqAt (targetSite α) p a x) h ∧ Pf Γ (eqAt (targetSite α) p b y) h

theorem Link.fixed (na : Pf Γ (named (targetSite α) a) 512)
    (nx : Pf Γ (named (targetSite α) x) T) (sx : Pf Γ (.mem x S) T)
    (xx : Pf Γ (entry (α 5) x x) T) (ax : Pf Γ (eqAt (targetSite α) p a x) 512) :
    Link Γ α S p a a (2*T) :=
  ⟨pad na (by decide),pad na (by decide),x,x,nx,nx,sx,xx,pad ax (by decide),pad ax (by decide)⟩

theorem Link.ofRow (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (na : Pf Γ (named (targetSite α) a) 512) (h : RowAt Γ α S J p a x b) :
    Link Γ α S p a b (2*T) :=
  ⟨pad na (by decide),h.image,x,b,h.live,h.image,h.old,h.link,h.same,
    pad (Force.ap (A.here.refl p b) vp) (by decide)⟩

theorem Link.map (bnd : Link Γ α S p a b h) (e : Force.extend f Γ Δ) :
    Link Δ (f ∘ α) (f S) (f p) (f a) (f b) h := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  exact ⟨carry e bnd.live,carry e bnd.image,f x,f y,carry e nx,carry e ny,carry e sx,
    carry e xy,carryEq e ax,carryEq e by'⟩

theorem Link.grow (bnd : Link Γ α S p a b h) (k : h ≤ d) : Link Γ α S p a b d := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  exact ⟨bnd.live,bnd.image,x,y,nx,ny,sx,xy,pad ax k,pad by' k⟩

theorem Link.lower (bnd : Link Γ α S p a b h) (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5)) :
    Link Γ α S q a b (max h T+30) := by
  obtain ⟨x,y,nx,ny,sx,xy,ax,by'⟩ := bnd.reps
  have desc {i j : Fin n} (v : Pf Γ (eqAt (targetSite α) p i j) h) :
      Pf Γ (eqAt (targetSite α) q i j) (max h T+30) := by
    have k : Pf Γ (tr (targetSite α) p (two i j) (.eq 0 1)) h := by
      rw [Collection.Cross.eqTr]; exact v
    have z := Force.down A.order (by decide) (pad vp (by decide)) (pad vq (by decide)) qp k
    rw [Collection.Cross.eqTr] at z
    exact pad z (by simp only [depth];omega)
  exact ⟨bnd.live,bnd.image,x,y,nx,ny,sx,xy,desc ax,desc by'⟩

private theorem relate {a' b' c' : Fin n} (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (na : Pf Γ (named (targetSite α) a) T)
    (nb : Pf Γ (named (targetSite α) b) T)
    (nc : Pf Γ (named (targetSite α) C) T)
    (na' : Pf Γ (named (targetSite α) a') T)
    (nb' : Pf Γ (named (targetSite α) b') T)
    (nc' : Pf Γ (named (targetSite α) c') T)
    (ea : Pf Γ (eqAt (targetSite α) p a a') h)
    (eb : Pf Γ (eqAt (targetSite α) p b b') h)
    (ec : Pf Γ (eqAt (targetSite α) p C c') h) (sz : h ≤ 2^248) :
    Force.Related Γ (targetSite α) p (three a b C) (three a' b' c') (2^249) := by
  refine Force.Congruence.relate A.congruence (pad vp (by decide)) ?_ ?_ ?_
  · exact Fin.cases (pad na (by decide)) (Fin.cases (pad nb (by decide))
      (Fin.cases (pad nc (by decide)) fun i => i.elim0))
  · exact Fin.cases (pad na' (by decide)) (Fin.cases (pad nb' (by decide))
      (Fin.cases (pad nc' (by decide)) fun i => i.elim0))
  exact Fin.cases (pad ea sz) (Fin.cases (pad eb sz) (Fin.cases (pad ec sz) fun i => i.elim0))

theorem Tools.send (tfr : Tools ps) (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (lx : Link Γ α S p x X h) (ly : Link Γ α S p y Y h) (lz : Link Γ α S p z Z h)
    (small : h ≤ 2^248) (sh : depth P ≤ 99) (dr : Down P d) (budget : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p (three x y z) P) (70*T)) :
    Pf Γ (tr (targetSite α) p (three X Y Z) P) (271*T) := by
  have A := Listing.basis c.frame.head.origin
  obtain ⟨a,a',na,na',sa,la,xa,xa'⟩ := lx.reps
  obtain ⟨b,b',nb,nb',sb,lb,yb,yb'⟩ := ly.reps
  obtain ⟨l,l',nl,nl',sl,ll,zl,zl'⟩ := lz.reps
  have start := relate A vp lx.live ly.live lz.live na nb nl xa yb zl small
  have last := relate A vp lx.image ly.image lz.image na' nb' nl' xa' yb' zl' small
  have old := Collection.changeSlots A vp start (sh.trans (by decide)) yes
  have live := Collection.Cross.atThree (Q:=fun t => Pf Γ (.mem t S) T)
    (x:=a) (y:=b) (z:=l) sa sb sl
  have links := Collection.Cross.atLinks (x:=a) (y:=b) (z:=l) (x':=a') (y':=b') (z':=l')
    la lb ll
  have sent := Run.send (σ:=three a b l) (τ:=three a' b' l') tfr.run tfr.rooms tfr.paid
    c.frame.head.origin c.dom (pad vp (by decide)) (pad pin (by decide))
    live links sh dr budget (pad old (by decide))
  exact pad (Collection.changeSlots A vp last.flip (sh.trans (by decide)) sent) (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
