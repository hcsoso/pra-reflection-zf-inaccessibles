import TimeTravelZF.LinkVaultDynamicBooks

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Dynamic.Dispatch
open Frozen
variable {zs shelf : Term n} {driver : Program 4} {R : Formula n}
open Library Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
variable (old : Shadow.Tracked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs shelf)
  (step : Next Δ driver p i R)
include old step

def atCut (A : F) (u v : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.cut A u v,o,m,Γ⟩) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have shape := Encode.two ea same (Encode.ident (Source.Quote.addr u (A :: Γ))) (Encode.ident (Source.Quote.addr v (A.neg :: Γ)))
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have left := Library.Encode.accept (Δ := test :: Δ) lt (h.append (.left .here))
  have right := Library.Encode.accept (Δ := test :: Δ) lt (h.append (.right .here))
  exact .impIntro (step (Dynamic.quotedCut active
    (transport (.refl _) (cons ea same).symmEq left)
    (transport (.refl _) (cons (Encode.tag 8 ea) same).symmEq right)))

def atKeep (H : Ctx) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.keep H u,o,m,Γ⟩)
    (ok : (Tree.keep H u).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,selectable_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have shape := Encode.one 1 (Encode.ident (Encode.env H)) same (Encode.ident (Source.Quote.addr u H))
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  exact .impIntro (step (active.restrict (Library.Encode.subset H ok.1 same)
    (Library.Encode.accept lt (h.append (.keep .here)))))

def atClash (A : F) (h : Reach (startAt idx) path ⟨.clash A,o,m,Γ⟩)
    (ok : (Tree.clash A).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have active := Dispatch.cell (weaken old test) (eq.eqTrans (tip ea same))
  have both := Proof.conjIntro (presentAt same ok.1 ea) (presentAt same ok.2 (Encode.tag 8 ea))
  exact .impIntro (step (Dynamic.clash active (.conjIntro (cellContext _ _ _ _ _)
    ((clashTest (clashCell (val (form A)) ctx) (val (form A)) ctx _ _
      (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _)).intro (.conjIntro (.refl _) both)))))

def atSplit (A B : F) (u v : Tree)
    (h : Reach (startAt idx) path ⟨.split A B u v,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.split A B u v,o,m,Γ⟩) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have eb := Encode.ident (Δ := test :: Δ) (form B)
  have pairEq := Encode.join ea eb
  have shape := Encode.cell 2 (Encode.tag 4 pairEq) same
    (tip ea (cons (Encode.tag 8 ea) same)) (tip eb (cons (Encode.tag 8 eb) same))
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  exact .impIntro (step (Dynamic.returnPair active (memberBridge (presentAt same ma ea))
    (memberBridge (presentAt same mb eb))
    (memberBridge (presentAt same no (Encode.tag 8 (Encode.tag 9 pairEq))))))

def atUnpack (A B : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Tree.unpack A B u).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have eb := Encode.ident (Δ := test :: Δ) (form B)
  have key := Encode.join ea eb
  have shape := Encode.one 3 key same (Encode.ident (Source.Quote.addr u (A :: B :: Γ)))
  have active := Dispatch.cell (weaken old test) (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have child := Encode.accept (Δ := test :: Δ) lt (h.append (.unpack .here))
  have left := (ea.eqTrans (pairFields.left (val (form A)) (val (form B))).symmEq)
  have right := (eb.eqTrans (pairFields.right (val (form A)) (val (form B))).symmEq)
  exact .impIntro (step (Dynamic.quotedUnpack active hit
    (transport (.refl _) (cons left (cons right same)).symmEq child)))
end Dynamic.Dispatch
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
