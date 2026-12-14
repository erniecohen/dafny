// The owner name intentionally matches the generated accessor cache local.
// A separate native implementation checks object identity, not just lengths.
function nativeFresh() {
  const seen = new WeakSet();
  let owner;
  owner = {
    __default: class {},
    Cell: class NativeCell {
      constructor(recurse = false) {
        const prototype = Object.getPrototypeOf(this);
        // Reading a prototype must not replace the accessor with shared storage.
        const probe = prototype.Items;
        for (const field of ['Items', 'Other', 'Matrix', 'Cube', 'Alias', 'Written', '_Fixed', '_Inherited']) {
          const descriptor = Object.getOwnPropertyDescriptor(prototype, field);
          if (!descriptor || typeof descriptor.get !== 'function' || typeof descriptor.set !== 'function' ||
              !descriptor.configurable || descriptor.enumerable ||
              Object.prototype.hasOwnProperty.call(this, field)) {
            throw new Error('incorrect fresh-default accessor: ' + field);
          }
        }
        // This is deliberately the first access to Written.
        const written = [new BigNumber(17)];
        this.Written = written;
        const mine = this.Items;
        if (mine === probe || mine !== this.Items || mine.length !== 0 || seen.has(mine) ||
            mine === this.Other || mine === this.Inherited || mine === this.Fixed || mine === this.Alias) {
          throw new Error('default arrays are shared or unstable');
        }
        for (const field of ['Items', 'Other', 'Matrix', 'Cube', 'Alias', '_Fixed', '_Inherited']) {
          const value = this[field];
          if (value !== this[field] || seen.has(value)) throw new Error('shared or unstable field default: ' + field);
          seen.add(value);
        }
        if (recurse) {
          const nested = new this.constructor(false);
          if (nested.Items === mine || this.Items !== mine) throw new Error('reentrant receiver lost its array');
        }
        if (this.Written !== written || !Object.prototype.hasOwnProperty.call(this, 'Written') ||
            this.Matrix.dims.some(n => !n.isZero()) || this.Cube.dims.some(n => !n.isZero())) throw new Error('native write or multidimensional default lost');
        // A write after a read must also replace the cached default.
        const other = this.Other;
        this.Other = [new BigNumber(29)];
        if (this.Other === other || !this.Other[0].isEqualTo(29)) throw new Error('write after read lost');
        this.Inherited = [new BigNumber(31)];
        this._Fixed = [];
        if (!this.Inherited[0].isEqualTo(31) || this.Fixed !== this._Fixed ||
            !Object.prototype.hasOwnProperty.call(this, '_Inherited') ||
            !Object.prototype.hasOwnProperty.call(this, '_Fixed')) throw new Error('backing-field write lost');
        this.SawDefaults = true;
      }
    },
    Generic: class {
      constructor(rtd) {
        if (!rtd || this.Data.length !== 0 || this.Data !== this.Data || seen.has(this.Data)) {
          throw new Error('generic empty-array default is shared or requires an instance descriptor');
        }
        seen.add(this.Data);
      }
    }
  };
  return owner;
}
let defaults = nativeFresh();
let RefinedFresh = nativeFresh();
