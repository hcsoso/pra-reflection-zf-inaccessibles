import TimeTravelZF.ArchiveLedger

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

namespace Ledger
variable {book : Term n}

def valid (N p s book : Term n) := Entries.allAt test book (world N p s)

def unpack (x : Term n) :
    Proof Δ (.eq (entry (fst x) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x)))) x) :=
  (mapTwo .pairCode (.refl _) ((mapTwo .pairCode (.refl _) (PairRange.allPairs _)).eqTrans
    (PairRange.allPairs _))).eqTrans (PairRange.allPairs _)

def evolve (old : Proof Δ (valid N p s book))
    (change : ∀ {u : Term n}, Link N (view s u) (view out u)) :
    Proof Δ (valid N p out book) := by
  refine Entries.move old ?_
  intro Γ x h
  have prev := decode ((mapTwo test (unpack x) (.refl (world N p s))).eqTrans h)
  exact (mapTwo test (unpack x).symmEq (.refl _)).eqTrans
    (encode (relocate change prev))

def draw (x k : Term n) (old : Proof Δ (valid N p s book)) :
    Proof Δ (valid N p (Birth.output N s x k) book) :=
  evolve old (fun {_} => Archive.draw _ _ _ _ _)

def trip (a d u v j z : Term n) (old : Proof Δ (valid N p s book)) :
    Proof Δ (valid N p (result s a d u v j z) book) :=
  evolve old (fun {_} => Archive.trip _ _ _ _ _ _ _ _ _)

def get (old : Proof Δ (valid N p s book))
    (e : Proof Δ (Travel.slot book i (entry u ctx xs a))) :
    Proof Δ (frozen N p s u ctx xs a) :=
  decode (Entries.get old e)

def insert (N s g ctx xs a book : Term n) :=
  snoc book (entry (Exit.page N s g) ctx xs a)

def store (g : Term n) (old : Proof Δ (valid N p s book)) (rows : Proof Δ (env N p s ctx xs a)) :
    Proof Δ (valid N p (Exit.dst N s g) (insert N s g ctx xs a book)) :=
  Entries.append (draw (index s g) (.numeral 2) old) (encode (freeze g rows))

def latest (N s g ctx xs a book : Term n) :
    Proof Δ (Travel.slot (insert N s g ctx xs a book) (size book)
      (entry (Exit.page N s g) ctx xs a)) := Birth.last _ _

def earlier (N s g ctx xs a : Term n) (h : Proof Δ (Travel.slot book i x)) :
    Proof Δ (Travel.slot (insert N s g ctx xs a book) i x) := Birth.keep _ h

end Ledger

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
