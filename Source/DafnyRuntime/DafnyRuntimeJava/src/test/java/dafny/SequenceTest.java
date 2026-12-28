package dafny;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Iterator;
import java.util.List;
import org.junit.jupiter.api.Test;

class SequenceTest {

  int[] testSequenceArr = new int[]{1, 3, 2, 4, 2, 4, 6, 5, 4, 1, 7};
  int[] testSequencePreArr = new int[]{1, 3, 2, 4, 2, 4};
  int[] testSequenceNPreArr = new int[]{1, 3, 2, 4, 2, 5};
  int[] testSequenceNPre2Arr = new int[]{1, 3, 2, 4, 2, 4, 6, 5, 4, 1, 7, 3};
  int[] testSequenceSubArr = new int[]{2, 4, 6, 5};
  int[] testSequenceTakeArr = new int[]{1, 3, 2, 4, 2};
  int[] testSequenceDropArr = new int[]{4, 6, 5, 4, 1, 7};
  int[] testSequenceEmptyArr = new int[]{};
  DafnySequence<? extends Integer> testSequence = DafnySequence.of(testSequenceArr);
  DafnySequence<? extends Integer> testSequencePre = DafnySequence.of(testSequencePreArr);
  DafnySequence<? extends Integer> testSequenceNPre = DafnySequence.of(testSequenceNPreArr);
  DafnySequence<? extends Integer> testSequenceNPre2 = DafnySequence.of(testSequenceNPre2Arr);
  DafnySequence<? extends Integer> testSequenceSub = DafnySequence.of(testSequenceSubArr);
  DafnySequence<? extends Integer> testSequenceDrop = DafnySequence.of(testSequenceDropArr);
  DafnySequence<? extends Integer> testSequenceTake = DafnySequence.of(testSequenceTakeArr);
  DafnySequence<? extends Integer> testSequenceEmpty = DafnySequence.of(testSequenceEmptyArr);
  DafnySequence<? extends Integer> testCopy = DafnySequence.of(testSequenceArr);
  DafnySequence<? extends Integer> testWrappedSequence = DafnySequence.unsafeWrapRawArray(TypeDescriptor.INT, testSequenceArr);

  @Test
  void testSequencePrefix() {
    assertTrue(testSequencePre.isPrefixOf(testSequence));
    assertFalse(testSequenceNPre.isPrefixOf(testSequence));
    assertFalse(testSequenceNPre2.isPrefixOf(testSequence));
    assertTrue(testSequence.isPrefixOf(testSequence));
    assertFalse(testSequence.isPrefixOf(testSequencePre));
  }

  @Test
  void testSequenceProperPrefix() {
    assertTrue(testSequencePre.isProperPrefixOf(testSequence));
    assertFalse(testSequence.isProperPrefixOf(testSequenceNPre));
    assertFalse(testSequence.isProperPrefixOf(testSequence));
    assertFalse(testSequenceNPre.isProperPrefixOf(testSequence));
    assertFalse(testSequenceNPre2.isProperPrefixOf(testSequence));
  }

  @Test
  void testSequenceConcatenate() {
    DafnySequence<? extends Integer> c = (DafnySequence<? extends Integer>)DafnySequence.<Integer>concatenate(testSequence, testSequencePre);
    assertEquals(c.length(), testSequencePre.length() + testSequence.length());
    for (int i = 0; i < testSequence.length(); i++) {
      assertEquals(c.select(i), testSequence.select(i));
    }
    for (int i = 0; i < testSequencePre.length(); i++) {
      assertEquals(c.select(i + testSequence.length()), testSequencePre.select(i));
    }
  }

  @Test
  void testSequenceLength() {
    assertEquals(11, testSequence.length());
    assertEquals(6, testSequencePre.length());
    assertEquals(6, testSequenceNPre.length());
    assertEquals(12, testSequenceNPre2.length());
  }

  @Test
  void testSequenceUpdate() {
    DafnySequence<? extends Integer> temp;
    temp = testSequence.update(5, 5);
    DafnySequence<? extends Integer> testUpdate = DafnySequence
        .of(1, 3, 2, 4, 2, 5, 6, 5, 4, 1, 7);
    assertEquals(temp, testUpdate);
    assertEquals(testSequence, testCopy);
  }

  @Test
  void testSequenceMembership() {
    assertTrue(testSequence.contains(1));
    assertTrue(testSequence.contains(2));
    assertTrue(testSequence.contains(3));
    assertTrue(testSequence.contains(4));
    assertTrue(testSequence.contains(5));
    assertTrue(testSequence.contains(6));
    assertTrue(testSequence.contains(7));
    assertFalse(testSequence.contains(8));
    assertFalse(testSequence.contains(9));
    assertFalse(testSequence.contains(10));
  }

  @Test
  void testSequenceSubsequenceStuff() {
    assertEquals(testSequenceSub, testSequence.subsequence(4, 8));
    assertEquals(testSequenceDrop, testSequence.drop(5));
    assertEquals(testSequenceTake, testSequence.take(5));
  }

  @Test
  void testSequenceMultisetConversion() {
    DafnyMultiset<Integer> m = new DafnyMultiset<>();
    m = DafnyMultiset.<Integer>update(m, 1, BigInteger.valueOf(2));
    m = DafnyMultiset.<Integer>update(m, 2, BigInteger.valueOf(2));
    m = DafnyMultiset.<Integer>update(m, 3, BigInteger.valueOf(1));
    m = DafnyMultiset.<Integer>update(m, 4, BigInteger.valueOf(3));
    m = DafnyMultiset.<Integer>update(m, 5, BigInteger.valueOf(1));
    m = DafnyMultiset.<Integer>update(m, 6, BigInteger.valueOf(1));
    m = DafnyMultiset.<Integer>update(m, 7, BigInteger.valueOf(1));
    DafnyMultiset<? extends Integer> c = testSequence.asDafnyMultiset();
    assertEquals(m, c);

  }

  @Test
  void testSequenceSlice() {
    List<Integer> l = new ArrayList<>();
    l.add(5);
    l.add(0);
    l.add(6);
    DafnySequence<? extends DafnySequence<? extends Integer>> sliced = testSequence.slice(l);
    Iterator<? extends DafnySequence<? extends Integer>> it = sliced.iterator();
    assertEquals(it.next(), testSequenceTake);
    assertEquals(it.next(), testSequenceEmpty);
    assertEquals(it.next(), testSequenceDrop);
  }

  @Test
  void testObjectMethods() {
    assertEquals(testSequence, testCopy);
    assertEquals(testSequence.hashCode(), testCopy.hashCode());
    assertEquals("[1, 3, 2, 4, 2, 4, 6, 5, 4, 1, 7]", testSequence.toString());
    assertEquals("[1, 3, 2, 4, 2, 4, 6, 5, 4, 1, 7]", testCopy.toString());
  }

  @Test
  @SuppressWarnings("all")
  void testNullFailures() {
    List<Integer> l = null;
    assertThrows(AssertionError.class, () -> DafnySequence.fromList(TypeDescriptor.INT, l));
    assertThrows(AssertionError.class, () -> testSequence.isPrefixOf(null));
    assertThrows(AssertionError.class, () -> testSequence.contains(null));
    assertThrows(AssertionError.class, () -> DafnySequence.<Integer>concatenate(testSequence, null));
    assertThrows(AssertionError.class, () -> DafnySequence.<Integer>concatenate(null, testSequence));
    assertThrows(AssertionError.class, () -> testSequence.update(1, null));
    assertThrows(AssertionError.class, () -> testSequence.slice(null));
    assertThrows(AssertionError.class, () -> {
      List<Integer> l1 = new ArrayList<>();
      l1.add(null);
      testSequence.slice(l1);
    });
    assertThrows(NullPointerException.class, () -> testSequence.forEach(null));
  }

  @Test
  void testIndexFailures() {
    assertThrows(AssertionError.class, () -> {
      testSequence.drop(13);
      testSequence.drop(-3);
      testSequence.take(13);
      testSequence.take(-3);
      testSequence.subsequence(-3, 4);
      testSequence.subsequence(3, 42);
      testSequence.subsequence(2, 1);
      testSequence.subsequence(testSequence.length(), testSequence.length());
      testSequence.update(45, 3);
      testSequence.update(-8, 3);
    });
  }

  @Test
  void testNullMembers() {
    Integer[] testNulls = new Integer[]{3, null, 2};
    assertThrows(NullPointerException.class, () -> DafnySequence.of(TypeDescriptor.INT, testNulls));
  }

  @Test
  void testArrayConversion() {
    assertEquals(testSequence, testWrappedSequence);
    int[] convertedArr = (int[]) testSequence.toRawArray();
    assertArrayEquals(convertedArr, testSequenceArr);

    byte[] byteArr = new byte[testSequenceArr.length];
    for (int i = 0; i < testSequenceArr.length; i++) {
      byteArr[i] = (byte) testSequenceArr[i];
    }

    DafnySequence<Byte> testByteSequence = DafnySequence.fromBytes(byteArr);
    DafnySequence<Byte> testWrappedByteSequence = DafnySequence.unsafeWrapBytes(byteArr);
    assertEquals(testByteSequence, testWrappedByteSequence);

    byte[] convertedByteArr = DafnySequence.toByteArray(testByteSequence);
    assertArrayEquals(byteArr, convertedByteArr);
  }

  // A sequence of a class or datatype may be converted to a sequence of a trait, so its array may be narrower than
  // the element type
  interface Parent {}
  static class A implements Parent {}
  static class B implements Parent {}
  static final TypeDescriptor<A> A_TYPE = TypeDescriptor.reference(A.class);
  static final TypeDescriptor<B> B_TYPE = TypeDescriptor.reference(B.class);
  static final TypeDescriptor<Parent> PARENT_TYPE = TypeDescriptor.reference(Parent.class);
  final A a = new A();
  final B b = new B();

  @SuppressWarnings("unchecked")
  static DafnySequence<Parent> convert(DafnySequence<? extends Parent> s) {
    return (DafnySequence<Parent>) s;
  }

  static void assertElements(DafnySequence<?> s, Object... expected) {
    assertEquals(expected.length, s.length());
    for (int i = 0; i < expected.length; i++) {
      assertSame(expected[i], s.select(i));
    }
    // the array of a slice is made from the descriptor of the whole
    for (int lo = 0; lo <= expected.length; lo++) {
      DafnySequence<?> slice = s.subsequence(lo, expected.length);
      assertEquals(expected.length - lo, slice.length());
      for (int i = lo; i < expected.length; i++) {
        assertSame(expected[i], slice.select(i - lo));
      }
    }
    Object[] raw = (Object[]) s.toRawArray();
    assertArrayEquals(expected, raw);
  }

  @Test
  void testConvertedConcatenation() {
    DafnySequence<Parent> as = convert(DafnySequence.of(A_TYPE, a, a));
    DafnySequence<Parent> bs = convert(DafnySequence.of(B_TYPE, b));
    DafnySequence<Parent> parents = DafnySequence.of(PARENT_TYPE, b, a);
    assertElements(DafnySequence.concatenate(as, bs), a, a, b);
    assertElements(DafnySequence.concatenate(bs, as), b, a, a);
    assertElements(DafnySequence.concatenate(as, parents), a, a, b, a);
    assertElements(DafnySequence.concatenate(parents, as), b, a, a, a);
    // the lazy concatenation of more than two
    assertElements(DafnySequence.concatenate(DafnySequence.concatenate(as, bs), DafnySequence.concatenate(as, parents)),
        a, a, b, a, a, b, a);
    // the wider array has the type of the wider operand
    assertSame(PARENT_TYPE, DafnySequence.concatenate(as, parents).elementType());
    // null fits anywhere
    assertElements(DafnySequence.concatenate(convert(DafnySequence.of(A_TYPE, a, null)), bs), a, null, b);
  }

  @Test
  void testConvertedConcatenationKeepsArrayType() {
    // all elements fit, so the array is as before
    DafnySequence<Parent> as = convert(DafnySequence.of(A_TYPE, a));
    DafnySequence<Parent> parents = DafnySequence.of(PARENT_TYPE, a, a);
    DafnySequence<Parent> c = DafnySequence.concatenate(as, parents);
    assertElements(c, a, a, a);
    assertSame(A_TYPE, c.elementType());
    assertEquals(A[].class, c.toRawArray().getClass());
    DafnySequence<Byte> bytes = DafnySequence.concatenate(DafnySequence.of((byte) 1), DafnySequence.of((byte) 2));
    assertEquals(byte[].class, bytes.toRawArray().getClass());
    assertEquals(byte[].class, bytes.<Byte>update(1, (byte) 3).toRawArray().getClass());
  }

  @Test
  void testConvertedUpdate() {
    DafnySequence<Parent> as = convert(DafnySequence.of(A_TYPE, a, a));
    DafnySequence<Parent> updated = as.<Parent>update(0, b);
    assertElements(updated, b, a);
    assertElements(as, a, a);
    assertElements(updated.<Parent>update(1, b), b, b);
    assertElements(DafnySequence.concatenate(as, as).<Parent>update(3, b), a, a, a, b);
    assertEquals(A[].class, as.<Parent>update(0, a).toRawArray().getClass());
  }

  @Test
  void testConvertedUpdateOfWiderArray() {
    // in a generic method, the array of the elements may be wider than the descriptor says
    @SuppressWarnings({"unchecked", "rawtypes"})
    DafnySequence<Parent> as = convert((DafnySequence<A>) DafnySequence.of((TypeDescriptor) A_TYPE, new Object[]{a, a}));
    assertElements(as.<Parent>update(0, b), b, a);
  }
}
