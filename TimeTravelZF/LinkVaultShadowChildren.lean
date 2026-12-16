import TimeTravelZF.LinkVaultShadowExpose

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
def parts (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (joinCode 9 a b) c z)) :
    Proof Δ (.conj (valid a (lhs c) (lhs z)) (valid b (rhs c) (rhs z))) := by
  have q := Proof.conjRight (Proof.conjRight (Proof.conjRight (read shape ok)))
  have halves := Proof.impElim (Proof.conjLeft q) (headEq _ _)
  have data := tailEq (Δ := Δ) (.numeral 9) (pair a b)
  exact .conjIntro (change ((mapOne .leftCode data).eqTrans (pairFields.left _ _)) (.conjLeft halves))
    (change ((mapOne .rightCode data).eqTrans (pairFields.right _ _)) (.conjRight halves))

def object (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (tagTerm 10 q) c z)) :
    Proof Δ (valid q (lhs c) (lhs z)) := by
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (read shape ok))))
  exact change (tailEq _ _) (.impElim (.conjLeft out) (headEq _ _))

def number (shape : Proof Δ (Cert.matchesAt f x c)) (ok : Proof Δ (valid (tagTerm 11 q) c z)) :
    Proof Δ (valid (Library.Partial.Walk.opened q (lhs x)) (lhs c) (lhs z)) := by
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (read shape ok))))
  exact change (mapTwo (Library.Partial.Walk.run false) (tailEq _ _) (.refl _))
    (.impElim (.conjRight out) (headEq _ _))

def split (left : Proof Δ (.eq (fst d) (val (form A))))
    (right : Proof Δ (.eq (snd d) (val (form B))))
    (shape : Proof Δ (Cert.matchesAt (tagTerm 9 d) x c))
    (ok : Proof Δ (valid (numeric w (tagTerm 9 d)) c z)) :
    Proof Δ (.conj (valid (numeric w (fst d)) (lhs c) (lhs z))
      (valid (numeric w (snd d)) (rhs c) (rhs z))) := by
  have eq : Proof Δ (.eq (tagTerm 9 d) (val (form (.conj A B)))) :=
    (mapTwo .nodeCode (.refl _) ((PairRange.allPairs d).symmEq.eqTrans
      (mapTwo .pairCode left right))).eqTrans (Library.Encode.tag 9
        (Library.Encode.join (Library.Encode.ident _) (Library.Encode.ident _))).symmEq
  have pairOk := parts (a := Library.Partial.label w 0 A) (b := Library.Partial.label w 0 B)
    shape (change (labelEq w eq) ok)
  exact .conjIntro (change (labelEq w left).symmEq (.conjLeft pairOk))
    (change (labelEq w right).symmEq (.conjRight pairOk))

def openObject (body : Proof Δ (.eq d (val (form A))))
    (shape : Proof Δ (Cert.matchesAt (tagTerm 10 d) x c))
    (ok : Proof Δ (valid (numeric w (tagTerm 10 d)) c z)) :
    Proof Δ (valid (numeric (Env.extended false w (lhs x)) d) (lhs c) (lhs z)) := by
  have eq : Proof Δ (.eq (tagTerm 10 d) (val (form (.ex A)))) :=
    (mapTwo .nodeCode (.refl _) body).eqTrans
      (Library.Encode.tag 10 (Library.Encode.ident _)).symmEq
  have out := object (q := Library.Partial.label w 0 A) shape (change (labelEq w eq) ok)
  have same := Frozen.codeEq (Δ := Δ) (w := Env.extended false w (lhs x)) (v := w)
    (Proof.conjRight (Env.extendEq false w (lhs x))) (.refl d)
  exact change (same.eqTrans (labelEq w body)).symmEq out

def openNumber (body : Proof Δ (.eq d (val (form A))))
    (shape : Proof Δ (Cert.matchesAt (tagTerm 11 d) x c))
    (ok : Proof Δ (valid (numeric w (tagTerm 11 d)) c z)) :
    Proof Δ (valid (numeric (Env.extended true w (lhs x)) d) (lhs c) (lhs z)) := by
  have eq : Proof Δ (.eq (tagTerm 11 d) (val (form (.exN A)))) :=
    (mapTwo .nodeCode (.refl _) body).eqTrans
      (Library.Encode.tag 11 (Library.Encode.ident _)).symmEq
  have out := number (q := Library.Partial.label w 1 A) shape (change (labelEq w eq) ok)
  exact change ((Library.Partial.Walk.openedEq w (lhs x) A).eqTrans (labelEq _ body).symmEq) out
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
