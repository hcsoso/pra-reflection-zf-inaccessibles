import TimeTravelZF.TripAgreementProofTreeDepthRunning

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

open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}

def Running.quotedCut (A : F) (u v : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.cut A u v,o,m,Γ⟩)
    (ok : (Tree.cut A u v).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let f := val (form A)
    let l := val (Source.Quote.addr u (A :: Γ))
    let r := val (Source.Quote.addr v (A.neg :: Γ))
    let N := (source driver).budget p
    let t := token N s g pc w xs l
    let ref := Links.ref (size log) f ctx ann refs
    let next := Links.add N s g f ctx pc w xs l ann refs log
    let m := markIndex N s g
    let x := Travel.denial m (.unary .succ m) (Exit.branch pc w) xs
    let z := packet t ref (Env.obj w)
    Running Δ driver gate p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g)
      r (push (neg f) ctx) (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      next (snoc stack ms) (snoc trees cs) (push t ann) (push ref refs)
      (push z ms) (push (node (header (neg f) x w z) .zero .zero) cs) := by
  simp only [Tree.check,Bool.and_eq_true] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have shape := Encode.two ea same (Encode.ident (Source.Quote.addr u (A :: Γ)))
    (Encode.ident (Source.Quote.addr v (A.neg :: Γ)))
  have active := old.change (e.eqTrans shape)
  exact active.right
    (Depth.change (.refl _) (Encode.cons ea same) (.refl _) (atPath lt (h.append (.left .here)) bound))
    (Depth.change (.refl _) (Encode.cons (Encode.tag 8 ea) same) (.refl _)
      (atPath lt (h.append (.right .here)) bound))
    (reflexive A (of_decide_eq_true ok.1.1).1 bound (cutBindings _ g old.early))

def Running.quotedKeep (H : Ctx) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.keep H u,o,m,Γ⟩)
    (ok : (Tree.keep H u).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs) :
    let N := (source driver).budget p
    let target := val (Encode.env H)
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board N g s)
      (val (Source.Quote.addr u H)) target pc w (Reindex.subset ctx target xs) log stack trees
      (Reindex.subset ctx target ann) (Reindex.subset ctx target refs)
      (Reindex.subset ctx target ms) (Reindex.subset ctx target cs) := by
  simp only [Tree.check,Bool.and_eq_true,selectable_iff] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have shape := Encode.one 1 (Encode.ident (Encode.env H)) same (Encode.ident (Source.Quote.addr u H))
  exact (old.change (e.eqTrans shape)).keep (Library.Encode.subset H ok.1 same)
    (atPath lt (h.append (.keep .here)) bound)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
