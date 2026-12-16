import TimeTravelZF.TripAgreementProofTreeDepthInstances

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

def Running.quotedUnpack (A B : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.unpack A B u,o,m,Γ⟩)
    (ok : (Tree.unpack A B u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let d := pair (val (form A)) (val (form B))
    let c := pick ctx cs (tagTerm 9 d)
    let a := pointer (lhs c)
    let b := pointer (rhs c)
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board ((source driver).budget p) g s)
      (val (Source.Quote.addr u (A :: B :: Γ))) (push (fst d) (push (snd d) ctx)) pc w
      (Links.projected ctx xs d) log stack trees
      (push (noteAt a) (push (noteAt b) ann)) (push (refAt a) (push (refAt b) refs))
      (push a (push b ms)) (push (lhs c) (push (rhs c) cs)) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := Encode.ident (Δ := Δ) (form B)
  have key := Encode.join ea eb
  have shape := Encode.one 3 key same (Encode.ident (Source.Quote.addr u (A :: B :: Γ)))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 9 key))
  have left := ea.eqTrans (pairFields.left (val (form A)) (val (form B))).symmEq
  have right := eb.eqTrans (pairFields.right (val (form A)) (val (form B))).symmEq
  exact ⟨Links.physical (old.run.change (eq.eqTrans shape)),
    Depth.change (.refl _) (cons left (cons right same)) (.refl _) (atPath lt (h.append (.unpack .here)) bound),
    old.sites,old.past,Store.atUnpack g old.data hit, Store.liveDraw _ (index s g) .one old.live,
    outputBase _ (index s g) .one old.early⟩

def Running.quotedObjectWitness (A : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.witness A u,o,m,Γ⟩)
    (ok : (Tree.witness A u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let d := val (form A)
    let v := Exit.get ctx xs (tagTerm 10 d)
    let c := lhs (pick ctx cs (tagTerm 10 d))
    let z := pointer c
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board ((source driver).budget p) g s)
      (val (Source.Quote.addr u (A :: Γ.map F.lift))) (push d (val (Encode.env (Γ.map F.lift))))
      pc (Env.extended false w (lhs v)) (push (rhs v) xs) log stack trees
      (push (noteAt z) ann) (push (refAt z) refs) (push z ms)
      (push c (ObjectLift.lifted w (lhs v) xs cs Γ)) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have shape := Encode.one 6 ea same (Encode.ident (Source.Quote.addr u (A :: Γ.map F.lift)))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 10 ea))
  let v := Exit.get ctx xs (tagTerm 10 (val (form A)))
  have child := atPath lt (h.append (.obj .here)) (Store.sizeObject (lhs v) bound)
  have edge := Proof.conjLeft (Proof.conjRight (Reframe.openObject (Store.lookup old.data hit)))
  exact ⟨Cert.Vault.witnessReady (old.run.change (eq.eqTrans shape)),
    Depth.change (.refl _) (cons ea (Encode.ident (Encode.env (Γ.map F.lift)))) (.refl _) child,
    old.sites,old.past,ObjectLift.atWitness g same old.data hit,
    Store.liveDraw _ (index s g) .one (Store.liveObject old.live edge),
    outputBase _ (index s g) .one (Env.objectLive old.early (.conjLeft edge))⟩

def Running.quotedNumberWitness (A : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.witnessN A u,o,m,Γ⟩)
    (ok : (Tree.witnessN A u).check o m Γ = true)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let d := val (form A)
    let v := Exit.get ctx xs (tagTerm 11 d)
    let c := lhs (pick ctx cs (tagTerm 11 d))
    let z := pointer c
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board ((source driver).budget p) g s)
      (val (Source.Quote.addr u (A :: Γ.map F.liftN))) (push d (val (Encode.env (Γ.map F.liftN))))
      pc (Env.extended true w (lhs v)) (push (rhs v) xs) log stack trees
      (push (noteAt z) ann) (push (refAt z) refs) (push z ms)
      (push c (NumericLift.lifted w (lhs v) xs cs Γ)) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have shape := Encode.one 8 ea same (Encode.ident (Source.Quote.addr u (A :: Γ.map F.liftN)))
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 11 ea))
  let v := Exit.get ctx xs (tagTerm 11 (val (form A)))
  have child := atPath lt (h.append (.num .here)) (Store.sizeNumber (lhs v) bound)
  exact ⟨Cert.Vault.numberReady (old.run.change (eq.eqTrans shape)),
    Depth.change (.refl _) (cons ea (Encode.ident (Encode.env (Γ.map F.liftN)))) (.refl _) child,
    old.sites,old.past,NumericLift.atWitness g same old.data hit,
    Store.liveDraw _ (index s g) .one (Store.liveNumber (lhs v) old.live),
    outputBase _ (index s g) .one (Env.numberLive (lhs v) old.early)⟩
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
